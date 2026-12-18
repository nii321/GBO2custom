/**
 * GBO2 Custom Parts Exact Optimizer
 *
 * 厳密分枝限定法（Branch & Bound）による高速・厳密最適化モジュール。
 * - 耐久指数最大化: 分数計画法（Dinkelbach変換）+ 3次元サロゲート緩和 + 支配関係 + Int32ビットマスク + ビームサーチ初期解
 * - 火力指数最大化: 双線形項の厳密線形上界 + 3次元サロゲート緩和 + 支配関係 + Int32ビットマスク + ビームサーチ初期解
 * - スラ量最大化  : 上限キャップ考慮の厳密分枝限定法 + 支配関係 + Int32ビットマスク + ビームサーチ初期解
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory();
  } else {
    root.Gbo2Optimizer = factory();
  }
}(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const EPS = 1e-7;

  function getCappedBonus(base, bonus, limit) {
    if (limit === undefined || limit === null) return bonus;
    if (base >= limit) return 0;
    if (base + bonus > limit) return limit - base;
    return bonus;
  }

  function getPartEffectStatic(part, stat, machineLevel, enhanceStage, selectedCategory) {
    let effect = 0;
    if (part.levelEffects) {
      const baseEffect = part.levelEffects.base[stat] || 0;
      const perLevelEffect = part.levelEffects.perLevel[stat] || 0;
      const maxBonus = part.levelEffects.maxBonus[stat] || 0;
      if (perLevelEffect > 0) {
        const levelBonus = Math.min((machineLevel - 1) * perLevelEffect, maxBonus - baseEffect);
        effect = baseEffect + levelBonus;
      } else {
        effect = baseEffect;
      }
    } else if (part.enhanceEffects) {
      const stages = Object.keys(part.enhanceEffects).map(Number).sort((a, b) => a - b);
      for (let i = 0; i < stages.length; i++) {
        const stage = stages[i];
        if (enhanceStage >= stage) {
          effect = part.enhanceEffects[stage][stat] || 0;
        } else {
          break;
        }
      }
    } else {
      effect = part[stat] || 0;
    }

    const categoryBonus = (selectedCategory && part.categoryEffects && part.categoryEffects[selectedCategory])
      ? (part.categoryEffects[selectedCategory][stat] || 0)
      : 0;
    return effect + categoryBonus;
  }

  function countsExpansionSkill(part, selectedExpansionSkill) {
    if (!part || !selectedExpansionSkill || !selectedExpansionSkill.category || !selectedExpansionSkill.effect) {
      return false;
    }
    const cat = selectedExpansionSkill.category;
    if (Array.isArray(cat)) return cat.indexOf(part.category) !== -1;
    return part.category === cat;
  }

  function hasConflictWithInitial(part, equippedNames, equippedTypes, equippedCTags, equippedETags) {
    if (equippedNames.has(part.name)) return true;
    if (part.type && equippedTypes.has(part.type)) return true;
    if (part.conflictTags) {
      for (let i = 0; i < part.conflictTags.length; i++) {
        if (equippedETags.has(part.conflictTags[i])) return true;
      }
    }
    if (part.effectTags) {
      for (let i = 0; i < part.effectTags.length; i++) {
        if (equippedCTags.has(part.effectTags[i])) return true;
      }
    }
    return false;
  }

  function buildInitialConflictSets(currentEquipped) {
    const equippedNames = new Set();
    const equippedTypes = new Set();
    const equippedCTags = new Set();
    const equippedETags = new Set();
    for (let i = 0; i < currentEquipped.length; i++) {
      const p = currentEquipped[i];
      if (!p) continue;
      equippedNames.add(p.name);
      if (p.type) equippedTypes.add(p.type);
      if (p.conflictTags) {
        for (let k = 0; k < p.conflictTags.length; k++) equippedCTags.add(p.conflictTags[k]);
      }
      if (p.effectTags) {
        for (let k = 0; k < p.effectTags.length; k++) equippedETags.add(p.effectTags[k]);
      }
    }
    return { equippedNames, equippedTypes, equippedCTags, equippedETags };
  }

  /**
   * 候補パーツ配列にコンパクトな Int32 ビットマスク（複数回現れる type と、
   * conflictTags/effectTags 両方に現れる tag のみ）を割り当てる。
   */
  function assignCompactMasks(records) {
    const typeCount = new Map();
    const allCTags = new Set();
    const allETags = new Set();
    for (let i = 0; i < records.length; i++) {
      const r = records[i];
      if (r.type) typeCount.set(r.type, (typeCount.get(r.type) || 0) + 1);
      for (let k = 0; k < r.cTags.length; k++) allCTags.add(r.cTags[k]);
      for (let k = 0; k < r.eTags.length; k++) allETags.add(r.eTags[k]);
    }

    const typeBit = new Map();
    let tbCur = 0;
    typeCount.forEach((cnt, t) => {
      if (cnt > 1) typeBit.set(t, tbCur++);
    });

    const tagBit = new Map();
    let gbCur = 0;
    allCTags.forEach((g) => {
      if (allETags.has(g)) tagBit.set(g, gbCur++);
    });

    for (let i = 0; i < records.length; i++) {
      const r = records[i];
      r.tMask = (r.type && typeBit.has(r.type)) ? (1 << typeBit.get(r.type)) : 0;
      let cm = 0;
      let em = 0;
      for (let k = 0; k < r.cTags.length; k++) {
        const b = tagBit.get(r.cTags[k]);
        if (b !== undefined) cm |= (1 << b);
      }
      for (let k = 0; k < r.eTags.length; k++) {
        const b = tagBit.get(r.eTags[k]);
        if (b !== undefined) em |= (1 << b);
      }
      r.cMask = cm;
      r.eMask = em;
    }

    return { typeBitCount: tbCur, tagBitCount: gbCur };
  }

  /**
   * 排他的な支配パーツ（同一typeまたは相互競合で完全下位互換）を事前除外する。
   */
  function filterMutuallyExclusiveDominated(records, dominates) {
    const kept = [];
    const n = records.length;
    for (let i = 0; i < n; i++) {
      const b = records[i];
      let dropped = false;
      for (let j = 0; j < n; j++) {
        if (i === j) continue;
        const a = records[j];
        const mutuallyExclusive =
          (a.tMask !== 0 && (a.tMask & b.tMask) !== 0) ||
          ((a.cMask & b.eMask) !== 0) ||
          ((a.eMask & b.cMask) !== 0);
        if (!mutuallyExclusive) continue;
        if (dominates(a, b)) {
          const equal = dominates(b, a);
          if (!equal || j < i) {
            dropped = true;
            break;
          }
        }
      }
      if (!dropped) kept.push(b);
    }
    return kept;
  }

  /**
   * ソート済み候補配列に対し、厳密な支配前提条件（prereqIdx）を構築する。
   * A(i) が B(j) を全軸スロット<=・全性能>=・追加制約なし・typeなし で支配し、
   * かつ A と B が共存可能なら、A を選んでいない枝では B を選ばなくてよい（対称性破り含む）。
   */
  function buildPrerequisiteIndices(records, dominates) {
    const n = records.length;
    const prereqIdx = new Int16Array(n);
    prereqIdx.fill(-1);
    for (let j = 0; j < n; j++) {
      const b = records[j];
      for (let i = j - 1; i >= 0; i--) {
        const a = records[i];
        if (a.tMask !== 0) continue;
        if ((a.cMask & b.eMask) !== 0 || (a.eMask & b.cMask) !== 0) continue;
        if (dominates(a, b)) {
          prereqIdx[j] = i;
          break;
        }
      }
    }
    return prereqIdx;
  }

  /**
   * 上位 remK 件の合計を高速計算して上界判定を行う（挿入ソート不要・最小限の比較）。
   */
  function topKSumLessThan(vals, cnt, remK, threshold) {
    if (remK >= cnt) return false;
    if (remK === 1) {
      let m1 = 0;
      for (let k = 0; k < cnt; k++) {
        if (vals[k] > m1) m1 = vals[k];
      }
      return m1 < threshold;
    }
    if (remK === 2) {
      let m1 = 0, m2 = 0;
      for (let k = 0; k < cnt; k++) {
        const v = vals[k];
        if (v > m1) { m2 = m1; m1 = v; }
        else if (v > m2) { m2 = v; }
      }
      return (m1 + m2) < threshold;
    }
    // remK は最大 7 程度。小さい固定長バッファで上位 remK 個を維持する。
    // 呼び出し元の scratch を使わずローカルの高速チェック（cnt <= 70）
    let sum = 0;
    // vals を破壊しないよう topArr を使う代わりに、簡易選択で remK <= 7 を処理
    // （呼び出し頻度が高いため、ここでは 3〜7 をループ内で直接計算）
    let top0 = 0, top1 = 0, top2 = 0, top3 = 0, top4 = 0, top5 = 0, top6 = 0;
    if (remK === 3) {
      for (let k = 0; k < cnt; k++) {
        const v = vals[k];
        if (v > top0) { top2 = top1; top1 = top0; top0 = v; }
        else if (v > top1) { top2 = top1; top1 = v; }
        else if (v > top2) { top2 = v; }
      }
      return (top0 + top1 + top2) < threshold;
    }
    // remK >= 4 は rare（上位ノード）なので配列コピーで部分選択
    // すでに総和チェックは通過しているため、最小限のソートで十分
    let kLimit = remK;
    if (kLimit === 4) {
      for (let k = 0; k < cnt; k++) {
        const v = vals[k];
        if (v > top0) { top3 = top2; top2 = top1; top1 = top0; top0 = v; }
        else if (v > top1) { top3 = top2; top2 = top1; top1 = v; }
        else if (v > top2) { top3 = top2; top2 = v; }
        else if (v > top3) { top3 = v; }
      }
      return (top0 + top1 + top2 + top3) < threshold;
    }
    // remK = 5..7
    const top = [0, 0, 0, 0, 0, 0, 0];
    for (let k = 0; k < cnt; k++) {
      const v = vals[k];
      if (v > top[kLimit - 1]) {
        let p = kLimit - 1;
        while (p > 0 && top[p - 1] < v) {
          top[p] = top[p - 1];
          p--;
        }
        top[p] = v;
      }
    }
    for (let p = 0; p < kLimit; p++) sum += top[p];
    return sum < threshold;
  }

  /**
   * 事前確保済みバッファを使ったゼロアロケーション連続ナップサック上界判定。
   * ub < threshold なら true（枝刈り可能）を返す。
   */
  function fractionalKnapsackBelow(
    candVal, candCost, mCnt, capacity, freeVal, threshold,
    orderBuf, densBuf
  ) {
    if (freeVal >= threshold) return false;
    if (mCnt === 0 || capacity <= 0) return freeVal < threshold;

    for (let k = 0; k < mCnt; k++) {
      orderBuf[k] = k;
      densBuf[k] = candVal[k] / candCost[k];
    }
    // mCnt <= 70 なので挿入ソートが非常に高速
    for (let k = 1; k < mCnt; k++) {
      const ok = orderBuf[k];
      const dk = densBuf[ok];
      let j = k - 1;
      while (j >= 0 && densBuf[orderBuf[j]] < dk) {
        orderBuf[j + 1] = orderBuf[j];
        j--;
      }
      orderBuf[j + 1] = ok;
    }

    let ub = freeVal;
    let remCap = capacity;
    for (let k = 0; k < mCnt; k++) {
      const p = orderBuf[k];
      const c = candCost[p];
      if (c <= remCap) {
        ub += candVal[p];
        remCap -= c;
      } else {
        ub += candVal[p] * (remCap / c);
        break;
      }
    }
    return ub < threshold;
  }

  /**
   * 3次元スロットに対するサロゲート緩和 + 合計スロット緩和の両方で連続ナップサック上界をチェック。
   */
  function checkSlotKnapsackPrune(
    candVal, candOrigIdx, cnt,
    slotS, slotM, slotL, slotTot,
    remS, remM, remL,
    threshold,
    kValBuf, kCostBuf, orderBuf, densBuf
  ) {
    // 1. サロゲート 3D 重み（残余が少ない軸ほどコストを高く重み付け）
    const ws = remS > 0 ? (1 / remS) : 0;
    const wm = remM > 0 ? (1 / remM) : 0;
    const wl = remL > 0 ? (1 / remL) : 0;
    const capSur = (remS > 0 ? 1 : 0) + (remM > 0 ? 1 : 0) + (remL > 0 ? 1 : 0);

    let freeVal = 0;
    let mCnt = 0;
    for (let k = 0; k < cnt; k++) {
      const idx = candOrigIdx[k];
      const c = ws * slotS[idx] + wm * slotM[idx] + wl * slotL[idx];
      if (c <= 0) {
        freeVal += candVal[k];
      } else {
        kValBuf[mCnt] = candVal[k];
        kCostBuf[mCnt] = c;
        mCnt++;
      }
    }
    if (fractionalKnapsackBelow(kValBuf, kCostBuf, mCnt, capSur, freeVal, threshold, orderBuf, densBuf)) {
      return true;
    }

    // 2. 合計スロット緩和（3軸が偏っているときに別角度から締める）
    const remTot = remS + remM + remL;
    if (capSur > 1 && remTot > 0) {
      let freeVal2 = 0;
      let mCnt2 = 0;
      for (let k = 0; k < cnt; k++) {
        const idx = candOrigIdx[k];
        const t = slotTot[idx];
        if (t <= 0) {
          freeVal2 += candVal[k];
        } else {
          kValBuf[mCnt2] = candVal[k];
          kCostBuf[mCnt2] = t;
          mCnt2++;
        }
      }
      if (fractionalKnapsackBelow(kValBuf, kCostBuf, mCnt2, remTot, freeVal2, threshold, orderBuf, densBuf)) {
        return true;
      }
    }

    return false;
  }

  // =========================================================================
  // 1. 耐久指数最大化（Exact Branch & Bound + Dinkelbach Linearization）
  // =========================================================================
  function maximizeDurability(params) {
    const {
      candidates,
      currentEquipped,
      slots, // { short, middle, long }
      used,  // { short, middle, long }
      base,  // { hp, ballistic, beam, melee }
      ratios, // { ballistic, beam, melee }
      impactDispersion, // { ballisticLowRatio, beamHighRatio, meleeHighRatio }
      selectedExpansionSkill,
      baseLimits,
      machineLevel,
      enhanceStage,
      selectedCategory
    } = params;

    const slotShort = slots.short || 0;
    const slotMiddle = slots.middle || 0;
    const slotLong = slots.long || 0;
    const usedShort0 = used.short || 0;
    const usedMiddle0 = used.middle || 0;
    const usedLong0 = used.long || 0;

    const emptyPositions = [];
    let initialNonNullCount = 0;
    for (let i = 0; i < currentEquipped.length; i++) {
      if (currentEquipped[i] == null) emptyPositions.push(i);
      else initialNonNullCount++;
    }
    const maxAddCount = Math.max(0, Math.min(emptyPositions.length, 8 - initialNonNullCount));

    const skillEffect = selectedExpansionSkill?.effect || null;
    const skillBonus = selectedExpansionSkill?.bonus || {};
    const skillLimit = selectedExpansionSkill?.limit || {};

    const ratioBal = ratios.ballistic || 0;
    const ratioBeam = ratios.beam || 0;
    const ratioMelee = ratios.melee || 0;
    const ratioTotal = ratioBal + ratioBeam + ratioMelee;
    const ratioNorm = ratioTotal > 0 ? (1 / ratioTotal) : 0;
    const wBal = ratioBal * ratioNorm;
    const wBeam = ratioBeam * ratioNorm;
    const wMelee = ratioMelee * ratioNorm;

    const impactBalLow = impactDispersion?.ballisticLowRatio || 0;
    const impactBeamHigh = impactDispersion?.beamHighRatio || 0;
    const impactMeleeHigh = impactDispersion?.meleeHighRatio || 0;

    const baseLimBal = (baseLimits.ballistic ?? null) !== null ? (baseLimits.ballistic + (skillLimit.ballistic || 0)) : null;
    const baseLimBeam = (baseLimits.beam ?? null) !== null ? (baseLimits.beam + (skillLimit.beam || 0)) : null;
    const baseLimMelee = (baseLimits.melee ?? null) !== null ? (baseLimits.melee + (skillLimit.melee || 0)) : null;

    const baseSkillHp = skillBonus.hp || 0;
    const baseSkillBal = skillBonus.ballistic || 0;
    const baseSkillBeam = skillBonus.beam || 0;
    const baseSkillMelee = skillBonus.melee || 0;
    const perCountHp = skillEffect?.hp || 0;
    const perCountBal = skillEffect?.ballistic || 0;
    const perCountBeam = skillEffect?.beam || 0;
    const perCountMelee = skillEffect?.melee || 0;

    function extractDefStats(p) {
      const hp = getPartEffectStatic(p, 'hp', machineLevel, enhanceStage, selectedCategory);
      const bal = getPartEffectStatic(p, 'ballistic', machineLevel, enhanceStage, selectedCategory);
      const beam = getPartEffectStatic(p, 'beam', machineLevel, enhanceStage, selectedCategory);
      const melee = getPartEffectStatic(p, 'melee', machineLevel, enhanceStage, selectedCategory);
      let hpP = 0, bP = 0, bmP = 0, mP = 0;
      let bR = 0, bmR = 0, mR = 0;
      if (p.specialEffects) {
        for (let k = 0; k < p.specialEffects.length; k++) {
          const e = p.specialEffects[k];
          if (!e) continue;
          if (e.type === 'hp_percent') hpP += e.value || 0;
          else if (e.type === 'ballistic_percent') bP += e.value || 0;
          else if (e.type === 'beam_percent') bmP += e.value || 0;
          else if (e.type === 'melee_percent') mP += e.value || 0;

          let val = e.value || 0;
          let levelEffectType = e.type;
          if (e.type === 'ballistic_reduction' && p.levelEffects?.base?.ballistic_reduction_overtune) {
            levelEffectType = 'ballistic_reduction_overtune';
          } else if (e.type === 'beam_reduction' && p.levelEffects?.base?.beam_reduction_overtune) {
            levelEffectType = 'beam_reduction_overtune';
          } else if (e.type === 'melee_reduction' && p.levelEffects?.base?.melee_reduction_overtune) {
            levelEffectType = 'melee_reduction_overtune';
          }
          if (p.levelEffects?.base?.[levelEffectType]) {
            val = getPartEffectStatic(p, levelEffectType, machineLevel, enhanceStage, selectedCategory);
          }
          if (e.type === 'ballistic_reduction') bR += val;
          else if (e.type === 'beam_reduction') bmR += val;
          else if (e.type === 'melee_reduction') mR += val;
        }
      }
      if (p.impactDispersion) {
        if (p.impactDispersion.stat === 'ballistic') {
          bR += p.impactDispersion.extraReduction * impactBalLow;
        } else if (p.impactDispersion.stat === 'beam') {
          bmR += p.impactDispersion.extraReduction * impactBeamHigh;
        } else if (p.impactDispersion.stat === 'melee') {
          mR += p.impactDispersion.extraReduction * impactMeleeHigh;
        }
      }
      const bLim = p.limitBonus?.ballistic || 0;
      const bmLim = p.limitBonus?.beam || 0;
      const mLim = p.limitBonus?.melee || 0;
      const sk = countsExpansionSkill(p, selectedExpansionSkill) ? 1 : 0;
      return { hp, bal, beam, melee, hpP, bP, bmP, mP, bR, bmR, mR, bLim, bmLim, mLim, sk };
    }

    // 初期装備の集計
    let initHpAdd = 0, initBalAdd = 0, initBeamAdd = 0, initMeleeAdd = 0;
    let initHpPct = 0, initBalPct = 0, initBeamPct = 0, initMeleePct = 0;
    let initBalRed = 0, initBeamRed = 0, initMeleeRed = 0;
    let initBalLim = 0, initBeamLim = 0, initMeleeLim = 0;
    let initSkillCount = 0;

    for (let i = 0; i < currentEquipped.length; i++) {
      const p = currentEquipped[i];
      if (!p) continue;
      const st = extractDefStats(p);
      initHpAdd += st.hp;
      initBalAdd += st.bal;
      initBeamAdd += st.beam;
      initMeleeAdd += st.melee;
      initHpPct += st.hpP;
      initBalPct += st.bP;
      initBeamPct += st.bmP;
      initMeleePct += st.mP;
      initBalRed += st.bR;
      initBeamRed += st.bmR;
      initMeleeRed += st.mR;
      initBalLim += st.bLim;
      initBeamLim += st.bmLim;
      initMeleeLim += st.mLim;
      initSkillCount += st.sk;
    }

    const initExpHp = baseSkillHp + perCountHp * initSkillCount;
    const initExpBal = baseSkillBal + perCountBal * initSkillCount;
    const initExpBeam = baseSkillBeam + perCountBeam * initSkillCount;
    const initExpMelee = baseSkillMelee + perCountMelee * initSkillCount;

    // 厳密評価関数（スキル増加分を折り込み可能かどうかを判定し、非負なら完全一致の高速版を使用）
    function evalExact(hpA, balA, beamA, melA, hpP, balP, beamP, melP, bR, bmR, mR, bL, bmL, mL, skAdd) {
      const lBal = baseLimBal !== null ? (baseLimBal + initBalLim + bL) : null;
      const lBeam = baseLimBeam !== null ? (baseLimBeam + initBeamLim + bmL) : null;
      const lMelee = baseLimMelee !== null ? (baseLimMelee + initMeleeLim + mL) : null;

      const bweBal = base.ballistic + initExpBal + perCountBal * skAdd;
      const bweBeam = base.beam + initExpBeam + perCountBeam * skAdd;
      const bweMelee = base.melee + initExpMelee + perCountMelee * skAdd;

      const rawBal = initBalAdd + balA;
      const rawBeam = initBeamAdd + beamA;
      const rawMelee = initMeleeAdd + melA;

      let tBal = Math.min(bweBal + getCappedBonus(bweBal, rawBal, lBal), lBal ?? Infinity);
      let tBeam = Math.min(bweBeam + getCappedBonus(bweBeam, rawBeam, lBeam), lBeam ?? Infinity);
      let tMelee = Math.min(bweMelee + getCappedBonus(bweMelee, rawMelee, lMelee), lMelee ?? Infinity);

      const totBalPct = initBalPct + balP;
      const totBeamPct = initBeamPct + beamP;
      const totMeleePct = initMeleePct + melP;
      if (totBalPct > 0) {
        tBal = Math.floor(tBal * (1 + totBalPct / 100));
        if (lBal !== null) tBal = Math.min(tBal, lBal);
      }
      if (totBeamPct > 0) {
        tBeam = Math.floor(tBeam * (1 + totBeamPct / 100));
        if (lBeam !== null) tBeam = Math.min(tBeam, lBeam);
      }
      if (totMeleePct > 0) {
        tMelee = Math.floor(tMelee * (1 + totMeleePct / 100));
        if (lMelee !== null) tMelee = Math.min(tMelee, lMelee);
      }

      let tHp = base.hp + initExpHp + perCountHp * skAdd + initHpAdd + hpA;
      const totHpPct = initHpPct + hpP;
      if (totHpPct > 0) {
        tHp = Math.floor(tHp * (1 + totHpPct / 100));
      }

      const denom =
        wBal * (1 - tBal / 100) * (1 - (initBalRed + bR) / 100) +
        wBeam * (1 - tBeam / 100) * (1 - (initBeamRed + bmR) / 100) +
        wMelee * (1 - tMelee / 100) * (1 - (initMeleeRed + mR) / 100);
      return denom > 0 ? (tHp / denom) : 0;
    }

    const initVal = evalExact(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    const initUsage = usedShort0 + usedMiddle0 + usedLong0;

    if (maxAddCount <= 0 || ratioTotal <= 0) {
      return {
        bestCombination: [...currentEquipped],
        bestValue: initVal,
        minSlotUsage: initUsage,
        stats: { nodes: 1, pruned: 0, candidateCount: 0 }
      };
    }

    const remS0 = slotShort - usedShort0;
    const remM0 = slotMiddle - usedMiddle0;
    const remL0 = slotLong - usedLong0;
    const conflictSets = buildInitialConflictSets(currentEquipped);

    // 候補パーツの抽出・事前フィルタリング
    const rawRecords = [];
    for (let i = 0; i < candidates.length; i++) {
      const p = candidates[i];
      if (!p) continue;
      if (hasConflictWithInitial(p, conflictSets.equippedNames, conflictSets.equippedTypes, conflictSets.equippedCTags, conflictSets.equippedETags)) {
        continue;
      }
      const s = p.slot.short || 0;
      const m = p.slot.middle || 0;
      const l = p.slot.long || 0;
      if (s > remS0 || m > remM0 || l > remL0) continue;

      const st = extractDefStats(p);
      // 割合が0の属性は耐久指数に一切寄与しない
      const effBalRaw = wBal > 0 ? st.bal : 0;
      const effBeamRaw = wBeam > 0 ? st.beam : 0;
      const effMeleeRaw = wMelee > 0 ? st.melee : 0;
      const effBalSkill = wBal > 0 ? perCountBal * st.sk : 0;
      const effBeamSkill = wBeam > 0 ? perCountBeam * st.sk : 0;
      const effMeleeSkill = wMelee > 0 ? perCountMelee * st.sk : 0;
      const effHp = st.hp + perCountHp * st.sk;
      const effBP = wBal > 0 ? st.bP : 0;
      const effBmP = wBeam > 0 ? st.bmP : 0;
      const effMP = wMelee > 0 ? st.mP : 0;
      const effBR = wBal > 0 ? st.bR : 0;
      const effBmR = wBeam > 0 ? st.bmR : 0;
      const effMR = wMelee > 0 ? st.mR : 0;
      const effBL = wBal > 0 ? st.bLim : 0;
      const effBmL = wBeam > 0 ? st.bmLim : 0;
      const effML = wMelee > 0 ? st.mLim : 0;

      // 耐久指数に1ミリも寄与しないパーツは確実に不要（スロット消費が増えるか同じなだけ）
      if (effHp <= 0 && (effBalRaw + effBalSkill) <= 0 && (effBeamRaw + effBeamSkill) <= 0 && (effMeleeRaw + effMeleeSkill) <= 0 &&
          st.hpP <= 0 && effBP <= 0 && effBmP <= 0 && effMP <= 0 &&
          effBR <= 0 && effBmR <= 0 && effMR <= 0 &&
          effBL <= 0 && effBmL <= 0 && effML <= 0) {
        continue;
      }

      rawRecords.push({
        part: p,
        s, m, l, tot: s + m + l,
        hp: st.hp, bal: effBalRaw, beam: effBeamRaw, melee: effMeleeRaw,
        effHp, effBal: effBalRaw + effBalSkill, effBeam: effBeamRaw + effBeamSkill, effMelee: effMeleeRaw + effMeleeSkill,
        hpP: st.hpP, bP: effBP, bmP: effBmP, mP: effMP,
        bR: effBR, bmR: effBmR, mR: effMR,
        bLim: effBL, bmLim: effBmL, mLim: effML,
        sk: st.sk,
        type: p.type || null,
        cTags: p.conflictTags || [],
        eTags: p.effectTags || []
      });
    }

    assignCompactMasks(rawRecords);

    const dominatesDef = (a, b) => {
      if (a.s > b.s || a.m > b.m || a.l > b.l) return false;
      if (a.effHp < b.effHp || a.effBal < b.effBal || a.effBeam < b.effBeam || a.effMelee < b.effMelee) return false;
      // 初期装備に負の装甲がない通常時は effBal で完全等価だが、万一の負装甲にも対応するため sk/raw も保護
      if (initBalAdd < 0 && (a.bal < b.bal || a.sk < b.sk)) return false;
      if (initBeamAdd < 0 && (a.beam < b.beam || a.sk < b.sk)) return false;
      if (initMeleeAdd < 0 && (a.melee < b.melee || a.sk < b.sk)) return false;
      if (a.hpP < b.hpP || a.bP < b.bP || a.bmP < b.bmP || a.mP < b.mP) return false;
      if (a.bR < b.bR || a.bmR < b.bmR || a.mR < b.mR) return false;
      if (a.bLim < b.bLim || a.bmLim < b.bmLim || a.mLim < b.mLim) return false;
      if ((a.tMask & ~b.tMask) !== 0) return false;
      if ((a.cMask & ~b.cMask) !== 0) return false;
      if ((a.eMask & ~b.eMask) !== 0) return false;
      return true;
    };

    const kept = filterMutuallyExclusiveDominated(rawRecords, dominatesDef);

    // 探索順序の決定: 乗算・上限系パーツを先頭に配置し、以降は効率降順
    const estDenom = Math.max(0.1,
      wBal * (1 - Math.min(50, base.ballistic) / 100) +
      wBeam * (1 - Math.min(50, base.beam) / 100) +
      wMelee * (1 - Math.min(50, base.melee) / 100));
    const estD = Math.max(1000, base.hp) / estDenom;
    for (let i = 0; i < kept.length; i++) {
      const r = kept[i];
      const lin = r.effHp + r.hpP * Math.max(1000, base.hp) / 100 + estD * (
        wBal * (r.effBal / 100 + r.bR / 100 + r.bP * 0.45 / 100 + r.bLim * 0.2 / 100) +
        wBeam * (r.effBeam / 100 + r.bmR / 100 + r.bmP * 0.45 / 100 + r.bmLim * 0.2 / 100) +
        wMelee * (r.effMelee / 100 + r.mR / 100 + r.mP * 0.45 / 100 + r.mLim * 0.2 / 100)
      );
      r.heur = lin / Math.max(0.5, r.tot);
      r.isSpecial = (r.hpP > 0 || r.bP > 0 || r.bmP > 0 || r.mP > 0 || r.bLim > 0 || r.bmLim > 0 || r.mLim > 0) ? 1 : 0;
    }

    kept.sort((a, b) => {
      if (a.isSpecial !== b.isSpecial) return b.isSpecial - a.isSpecial;
      if (Math.abs(b.heur - a.heur) > 1e-9) return b.heur - a.heur;
      return a.tot - b.tot;
    });

    const N = kept.length;
    if (N === 0) {
      return {
        bestCombination: [...currentEquipped],
        bestValue: initVal,
        minSlotUsage: initUsage,
        stats: { nodes: 1, pruned: 0, candidateCount: 0 }
      };
    }

    const prereqIdx = buildPrerequisiteIndices(kept, dominatesDef);

    // TypedArray 化（将来的な小数ステータスにも対応するため Float64Array を使用）
    const slotS = new Int16Array(N), slotM = new Int16Array(N), slotL = new Int16Array(N), slotTot = new Int16Array(N);
    const hpAdd = new Float64Array(N), balAdd = new Float64Array(N), beamAdd = new Float64Array(N), meleeAdd = new Float64Array(N);
    const effHpArr = new Float64Array(N), effBalArr = new Float64Array(N), effBeamArr = new Float64Array(N), effMeleeArr = new Float64Array(N);
    const hpPct = new Float64Array(N), balPct = new Float64Array(N), beamPct = new Float64Array(N), meleePct = new Float64Array(N);
    const balRed = new Float64Array(N), beamRed = new Float64Array(N), meleeRed = new Float64Array(N);
    const balLim = new Float64Array(N), beamLim = new Float64Array(N), meleeLim = new Float64Array(N);
    const skArr = new Uint8Array(N);
    const tMaskArr = new Int32Array(N), cMaskArr = new Int32Array(N), eMaskArr = new Int32Array(N);

    for (let i = 0; i < N; i++) {
      const r = kept[i];
      slotS[i] = r.s; slotM[i] = r.m; slotL[i] = r.l; slotTot[i] = r.tot;
      hpAdd[i] = r.hp; balAdd[i] = r.bal; beamAdd[i] = r.beam; meleeAdd[i] = r.melee;
      effHpArr[i] = r.effHp; effBalArr[i] = r.effBal; effBeamArr[i] = r.effBeam; effMeleeArr[i] = r.effMelee;
      hpPct[i] = r.hpP; balPct[i] = r.bP; beamPct[i] = r.bmP; meleePct[i] = r.mP;
      balRed[i] = r.bR; beamRed[i] = r.bmR; meleeRed[i] = r.mR;
      balLim[i] = r.bLim; beamLim[i] = r.bmLim; meleeLim[i] = r.mLim;
      skArr[i] = r.sk;
      tMaskArr[i] = r.tMask; cMaskArr[i] = r.cMask; eMaskArr[i] = r.eMask;
    }

    // 乗算・上限ボーナス系の共有 typeMask 検出とサフィックス最大値
    let hpPctSharedMask = -1;
    let limSharedMask = -1;
    for (let i = 0; i < N; i++) {
      if (hpPct[i] > 0) hpPctSharedMask = (hpPctSharedMask === -1) ? tMaskArr[i] : (hpPctSharedMask & tMaskArr[i]);
      if (balLim[i] > 0 || beamLim[i] > 0 || meleeLim[i] > 0) {
        limSharedMask = (limSharedMask === -1) ? tMaskArr[i] : (limSharedMask & tMaskArr[i]);
      }
    }
    if (hpPctSharedMask < 0) hpPctSharedMask = 0;
    if (limSharedMask < 0) limSharedMask = 0;

    const sufMaxHpPct = new Int16Array(N + 1);
    const sufMaxBalPct = new Int16Array(N + 1);
    const sufMaxBeamPct = new Int16Array(N + 1);
    const sufMaxMeleePct = new Int16Array(N + 1);
    const sufMaxBalLim = new Int16Array(N + 1);
    const sufMaxBeamLim = new Int16Array(N + 1);
    const sufMaxMeleeLim = new Int16Array(N + 1);

    for (let i = N - 1; i >= 0; i--) {
      sufMaxHpPct[i] = hpPctSharedMask ? Math.max(sufMaxHpPct[i + 1], hpPct[i]) : (sufMaxHpPct[i + 1] + Math.max(0, hpPct[i]));
      sufMaxBalPct[i] = sufMaxBalPct[i + 1] + Math.max(0, balPct[i]);
      sufMaxBeamPct[i] = sufMaxBeamPct[i + 1] + Math.max(0, beamPct[i]);
      sufMaxMeleePct[i] = sufMaxMeleePct[i + 1] + Math.max(0, meleePct[i]);
      sufMaxBalLim[i] = limSharedMask ? Math.max(sufMaxBalLim[i + 1], balLim[i]) : (sufMaxBalLim[i + 1] + Math.max(0, balLim[i]));
      sufMaxBeamLim[i] = limSharedMask ? Math.max(sufMaxBeamLim[i + 1], beamLim[i]) : (sufMaxBeamLim[i + 1] + Math.max(0, beamLim[i]));
      sufMaxMeleeLim[i] = limSharedMask ? Math.max(sufMaxMeleeLim[i + 1], meleeLim[i]) : (sufMaxMeleeLim[i + 1] + Math.max(0, meleeLim[i]));
    }

    let bestVal = initVal;
    let bestSlotUsage = initUsage;
    let bestPickedIndices = [];

    // ウォームスタート: 軽量ビームサーチ（幅 40）で最初から極めて強い下界を確保
    {
      let beam = [{
        idx: 0, s: usedShort0, m: usedMiddle0, l: usedLong0,
        tM: 0, cM: 0, eM: 0,
        hpA: 0, balA: 0, beamA: 0, melA: 0,
        hpP: 0, balP: 0, beamP: 0, melP: 0,
        bR: 0, bmR: 0, mR: 0,
        bL: 0, bmL: 0, mL: 0,
        sk: 0, picks: []
      }];
      for (let step = 0; step < maxAddCount; step++) {
        const next = [];
        for (let bi = 0; bi < beam.length; bi++) {
          const st = beam[bi];
          for (let i = st.idx; i < N; i++) {
            const ns = st.s + slotS[i], nm = st.m + slotM[i], nl = st.l + slotL[i];
            if (ns > slotShort || nm > slotMiddle || nl > slotLong) continue;
            const tm = tMaskArr[i];
            if (tm && (st.tM & tm)) continue;
            const cm = cMaskArr[i], em = eMaskArr[i];
            if ((cm && (cm & st.eM)) || (em && (em & st.cM))) continue;
            const nHpA = st.hpA + hpAdd[i], nBalA = st.balA + balAdd[i], nBeamA = st.beamA + beamAdd[i], nMelA = st.melA + meleeAdd[i];
            const nHpP = st.hpP + hpPct[i], nBalP = st.balP + balPct[i], nBeamP = st.beamP + beamPct[i], nMelP = st.melP + meleePct[i];
            const nBR = st.bR + balRed[i], nBmR = st.bmR + beamRed[i], nMR = st.mR + meleeRed[i];
            const nBL = st.bL + balLim[i], nBmL = st.bmL + beamLim[i], nML = st.mL + meleeLim[i];
            const nSk = st.sk + skArr[i];
            const score = evalExact(nHpA, nBalA, nBeamA, nMelA, nHpP, nBalP, nBeamP, nMelP, nBR, nBmR, nMR, nBL, nBmL, nML, nSk);
            const usage = ns + nm + nl;
            if (score > bestVal || (score === bestVal && usage < bestSlotUsage)) {
              bestVal = score;
              bestSlotUsage = usage;
              bestPickedIndices = st.picks.concat(i);
            }
            next.push({
              idx: i + 1, s: ns, m: nm, l: nl,
              tM: st.tM | tm, cM: st.cM | cm, eM: st.eM | em,
              hpA: nHpA, balA: nBalA, beamA: nBeamA, melA: nMelA,
              hpP: nHpP, balP: nBalP, beamP: nBeamP, melP: nMelP,
              bR: nBR, bmR: nBmR, mR: nMR,
              bL: nBL, bmL: nBmL, mL: nML,
              sk: nSk, score, picks: st.picks.concat(i)
            });
          }
        }
        if (next.length === 0) break;
        next.sort((a, b) => b.score - a.score);
        beam = next.slice(0, 40);
      }
    }

    // ゼロアロケーション用ワークバッファ
    const candVal = new Float64Array(N);
    const candOrigIdx = new Int16Array(N);
    const kValBuf = new Float64Array(N);
    const kCostBuf = new Float64Array(N);
    const orderBuf = new Int16Array(N);
    const densBuf = new Float64Array(N);
    const picked = new Uint8Array(N);
    const canPickTmp = new Uint8Array(N);
    const curPickStack = new Int16Array(maxAddCount);

    const baseStartHp = base.hp + initExpHp + initHpAdd;
    const baseStartBal = base.ballistic + initExpBal + Math.max(0, initBalAdd);
    const baseStartBeam = base.beam + initExpBeam + Math.max(0, initBeamAdd);
    const baseStartMelee = base.melee + initExpMelee + Math.max(0, initMeleeAdd);
    // 初期装備に負の装甲がある場合でも上界が過小にならないよう、raw < 0 のときはそのまま足すか下界ではなく上界なので max(init, init) で安全
    const safeStartBal = base.ballistic + initExpBal + initBalAdd;
    const safeStartBeam = base.beam + initExpBeam + initBeamAdd;
    const safeStartMelee = base.melee + initExpMelee + initMeleeAdd;
    const ubStartBal = initBalAdd < 0 ? Math.max(baseStartBal, safeStartBal) : safeStartBal;
    const ubStartBeam = initBeamAdd < 0 ? Math.max(baseStartBeam, safeStartBeam) : safeStartBeam;
    const ubStartMelee = initMeleeAdd < 0 ? Math.max(baseStartMelee, safeStartMelee) : safeStartMelee;

    let nodes = 0;
    let pruned = 0;

    function canPrune(
      start, remK, remS, remM, remL, uT, cC, cE,
      hpA, balA, beamA, melA, hpP, balP, beamP, melP,
      bR, bmR, mR, bL, bmL, mL, skAdd
    ) {
      const addHpPctMax = (hpPctSharedMask && (uT & hpPctSharedMask)) ? 0 : sufMaxHpPct[start];
      const addBalLimMax = (limSharedMask && (uT & limSharedMask)) ? 0 : sufMaxBalLim[start];
      const addBeamLimMax = (limSharedMask && (uT & limSharedMask)) ? 0 : sufMaxBeamLim[start];
      const addMeleeLimMax = (limSharedMask && (uT & limSharedMask)) ? 0 : sufMaxMeleeLim[start];
      const addBalPctMax = sufMaxBalPct[start];
      const addBeamPctMax = sufMaxBeamPct[start];
      const addMeleePctMax = sufMaxMeleePct[start];

      const maxHpMult = 1 + (initHpPct + hpP + addHpPctMax) / 100;
      const maxBalMult = 1 + (initBalPct + balP + addBalPctMax) / 100;
      const maxBeamMult = 1 + (initBeamPct + beamP + addBeamPctMax) / 100;
      const maxMeleeMult = 1 + (initMeleePct + melP + addMeleePctMax) / 100;

      const maxLimBal = baseLimBal !== null ? (baseLimBal + initBalLim + bL + addBalLimMax) : Infinity;
      const maxLimBeam = baseLimBeam !== null ? (baseLimBeam + initBeamLim + bmL + addBeamLimMax) : Infinity;
      const maxLimMelee = baseLimMelee !== null ? (baseLimMelee + initMeleeLim + mL + addMeleeLimMax) : Infinity;

      const curRawHp = baseStartHp + perCountHp * skAdd + hpA;
      const curRawBal = ubStartBal + perCountBal * skAdd + balA;
      const curRawBeam = ubStartBeam + perCountBeam * skAdd + beamA;
      const curRawMelee = ubStartMelee + perCountMelee * skAdd + melA;

      const a0Bal = Math.min(maxLimBal, curRawBal * maxBalMult) / 100;
      const a0Beam = Math.min(maxLimBeam, curRawBeam * maxBeamMult) / 100;
      const a0Melee = Math.min(maxLimMelee, curRawMelee * maxMeleeMult) / 100;

      const headBal = Math.max(0, maxLimBal / 100 - a0Bal);
      const headBeam = Math.max(0, maxLimBeam / 100 - a0Beam);
      const headMelee = Math.max(0, maxLimMelee / 100 - a0Melee);

      const r0Bal = (initBalRed + bR) / 100;
      const r0Beam = (initBeamRed + bmR) / 100;
      const r0Melee = (initMeleeRed + mR) / 100;

      const hp0 = curRawHp * maxHpMult;
      const denom0 =
        wBal * (1 - a0Bal) * (1 - r0Bal) +
        wBeam * (1 - a0Beam) * (1 - r0Beam) +
        wMelee * (1 - a0Melee) * (1 - r0Melee);

      // 目標: (hp0 + sum dHp) - bestVal * (denom0 - sum dDenom) >= 0
      const needed = bestVal * denom0 - hp0;
      if (needed <= EPS) return false;

      const cBalR = bestVal * wBal * (1 - a0Bal) / 100;
      const cBeamR = bestVal * wBeam * (1 - a0Beam) / 100;
      const cMeleeR = bestVal * wMelee * (1 - a0Melee) / 100;
      const cBalACoef = bestVal * wBal * (1 - r0Bal);
      const cBeamACoef = bestVal * wBeam * (1 - r0Beam);
      const cMeleeACoef = bestVal * wMelee * (1 - r0Melee);

      const hasHeadBal = headBal > 1e-12;
      const hasHeadBeam = headBeam > 1e-12;
      const hasHeadMelee = headMelee > 1e-12;

      let cnt = 0;
      let totalPosVal = 0;
      let sumEffHp = 0, sumEffBal = 0, sumEffBeam = 0, sumEffMelee = 0;
      let sumBalR = 0, sumBeamR = 0, sumMeleeR = 0;

      for (let i = start; i < N; i++) {
        canPickTmp[i] = 0;
        if (slotS[i] > remS || slotM[i] > remM || slotL[i] > remL) continue;
        const tm = tMaskArr[i];
        if (tm && (uT & tm)) continue;
        if ((cMaskArr[i] && (cMaskArr[i] & cE)) || (eMaskArr[i] && (eMaskArr[i] & cC))) continue;
        const pr = prereqIdx[i];
        if (pr >= 0 && (pr < start ? !picked[pr] : !canPickTmp[pr])) continue;
        canPickTmp[i] = 1;

        const eh = effHpArr[i];
        const eb = effBalArr[i];
        const ebm = effBeamArr[i];
        const em = effMeleeArr[i];
        const br = balRed[i];
        const bmr = beamRed[i];
        const mr = meleeRed[i];

        if (eh > 0) sumEffHp += eh;
        if (eb > 0) sumEffBal += eb;
        if (ebm > 0) sumEffBeam += ebm;
        if (em > 0) sumEffMelee += em;
        if (br > 0) sumBalR += br;
        if (bmr > 0) sumBeamR += bmr;
        if (mr > 0) sumMeleeR += mr;

        let v = eh > 0 ? (eh * maxHpMult) : 0;
        if (hasHeadBal && eb > 0) {
          const effAdd = Math.min(eb * maxBalMult / 100, headBal);
          v += cBalACoef * effAdd;
        }
        if (hasHeadBeam && ebm > 0) {
          const effAdd = Math.min(ebm * maxBeamMult / 100, headBeam);
          v += cBeamACoef * effAdd;
        }
        if (hasHeadMelee && em > 0) {
          const effAdd = Math.min(em * maxMeleeMult / 100, headMelee);
          v += cMeleeACoef * effAdd;
        }
        if (br > 0) v += cBalR * br;
        if (bmr > 0) v += cBeamR * bmr;
        if (mr > 0) v += cMeleeR * mr;

        if (v > 0) {
          candVal[cnt] = v;
          candOrigIdx[cnt] = i;
          totalPosVal += v;
          cnt++;
        }
      }

      const threshold = needed - EPS;
      if (totalPosVal < threshold) return true;

      // O(N) 成分別キャップ反映の厳密上界（装甲が上限飽和するケースを即座に刈る）
      {
        const ubHp = (curRawHp + sumEffHp) * maxHpMult;
        const ubBal = Math.min(maxLimBal, (curRawBal + sumEffBal) * maxBalMult) / 100;
        const ubBeam = Math.min(maxLimBeam, (curRawBeam + sumEffBeam) * maxBeamMult) / 100;
        const ubMelee = Math.min(maxLimMelee, (curRawMelee + sumEffMelee) * maxMeleeMult) / 100;
        const lbDenom =
          wBal * (1 - ubBal) * Math.max(0, 1 - (initBalRed + bR + sumBalR) / 100) +
          wBeam * (1 - ubBeam) * Math.max(0, 1 - (initBeamRed + bmR + sumBeamR) / 100) +
          wMelee * (1 - ubMelee) * Math.max(0, 1 - (initMeleeRed + mR + sumMeleeR) / 100);
        if (lbDenom > 0 && (ubHp / lbDenom) < bestVal - EPS) {
          return true;
        }
      }

      // 残り装備数 remK 個の上位和チェック
      if (topKSumLessThan(candVal, cnt, remK, threshold)) return true;

      // 3次元サロゲート + 合計スロット連続ナップサック上界チェック
      if (checkSlotKnapsackPrune(
        candVal, candOrigIdx, cnt,
        slotS, slotM, slotL, slotTot,
        remS, remM, remL,
        threshold,
        kValBuf, kCostBuf, orderBuf, densBuf
      )) {
        return true;
      }

      return false;
    }

    function dfs(
      start, depth, uS, uM, uL, uT, cC, cE,
      hpA, balA, beamA, melA, hpP, balP, beamP, melP,
      bR, bmR, mR, bL, bmL, mL, skAdd
    ) {
      nodes++;
      const val = evalExact(hpA, balA, beamA, melA, hpP, balP, beamP, melP, bR, bmR, mR, bL, bmL, mL, skAdd);
      const usage = uS + uM + uL;
      if (val > bestVal || (val === bestVal && usage < bestSlotUsage)) {
        bestVal = val;
        bestSlotUsage = usage;
        bestPickedIndices = Array.from(curPickStack.subarray(0, depth));
      }

      const remK = maxAddCount - depth;
      if (remK <= 0 || start >= N) return;

      const remS = slotShort - uS;
      const remM = slotMiddle - uM;
      const remL = slotLong - uL;
      if (canPrune(
        start, remK, remS, remM, remL, uT, cC, cE,
        hpA, balA, beamA, melA, hpP, balP, beamP, melP,
        bR, bmR, mR, bL, bmL, mL, skAdd
      )) {
        pruned++;
        return;
      }

      for (let i = start; i < N; i++) {
        const ns = uS + slotS[i];
        const nm = uM + slotM[i];
        const nl = uL + slotL[i];
        if (ns > slotShort || nm > slotMiddle || nl > slotLong) continue;

        const tm = tMaskArr[i];
        if (tm && (uT & tm)) continue;

        const cm = cMaskArr[i];
        const em = eMaskArr[i];
        if ((cm && (cm & cE)) || (em && (em & cC))) continue;

        const pr = prereqIdx[i];
        if (pr >= 0 && !picked[pr]) continue;

        picked[i] = 1;
        curPickStack[depth] = i;
        dfs(
          i + 1, depth + 1, ns, nm, nl, uT | tm, cC | cm, cE | em,
          hpA + hpAdd[i], balA + balAdd[i], beamA + beamAdd[i], melA + meleeAdd[i],
          hpP + hpPct[i], balP + balPct[i], beamP + beamPct[i], melP + meleePct[i],
          bR + balRed[i], bmR + beamRed[i], mR + meleeRed[i],
          bL + balLim[i], bmL + beamLim[i], mL + meleeLim[i],
          skAdd + skArr[i]
        );
        picked[i] = 0;
      }
    }

    dfs(0, 0, usedShort0, usedMiddle0, usedLong0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);

    const bestCombination = [...currentEquipped];
    for (let k = 0; k < bestPickedIndices.length; k++) {
      bestCombination[emptyPositions[k]] = kept[bestPickedIndices[k]].part;
    }

    return {
      bestCombination,
      bestValue: bestVal,
      minSlotUsage: bestSlotUsage,
      stats: { nodes, pruned, candidateCount: N }
    };
  }

  // =========================================================================
  // 2. 火力指数最大化（Exact Branch & Bound + Bilinear Linearization）
  // =========================================================================
  function maximizePower(params) {
    const {
      candidates,
      currentEquipped,
      slots, // { short, middle, long }
      used,  // { short, middle, long }
      base,  // { shooting, fighting }
      ratios, // { shooting, fighting, beamShooting, bulletShooting, categoryDamage }
      selectedExpansionSkill,
      baseLimits,
      machineLevel,
      enhanceStage,
      selectedCategory
    } = params;

    const slotShort = slots.short || 0;
    const slotMiddle = slots.middle || 0;
    const slotLong = slots.long || 0;
    const usedShort0 = used.short || 0;
    const usedMiddle0 = used.middle || 0;
    const usedLong0 = used.long || 0;

    const emptyPositions = [];
    let initialNonNullCount = 0;
    for (let i = 0; i < currentEquipped.length; i++) {
      if (currentEquipped[i] == null) emptyPositions.push(i);
      else initialNonNullCount++;
    }
    const maxAddCount = Math.max(0, Math.min(emptyPositions.length, 8 - initialNonNullCount));

    const skillEffect = selectedExpansionSkill?.effect || null;
    const skillBonus = selectedExpansionSkill?.bonus || {};
    const skillLimit = selectedExpansionSkill?.limit || {};

    const shootingRatio = ratios.shooting || 0;
    const fightingRatio = ratios.fighting || 0;
    const totalRatio = shootingRatio + fightingRatio;
    const normFactor = totalRatio > 0 ? (1 / totalRatio) : 0;
    const wS = shootingRatio * normFactor;
    const wF = fightingRatio * normFactor;

    const beamShootRatio = (ratios.beamShooting || 0) / 100;
    const bulletShootRatio = (ratios.bulletShooting || 0) / 100;
    const totalShootTypeRatio = beamShootRatio + bulletShootRatio;
    const shootTypeNorm = totalShootTypeRatio > 0 ? (1 / totalShootTypeRatio) : 0;
    const wBeamS = beamShootRatio * shootTypeNorm;
    const wBulletS = bulletShootRatio * shootTypeNorm;

    const catDmgRatio = ratios.categoryDamage || 0;

    const baseLimS = (baseLimits.shooting ?? null) !== null ? (baseLimits.shooting + (skillLimit.shooting || 0)) : null;
    const baseLimF = (baseLimits.fighting ?? null) !== null ? (baseLimits.fighting + (skillLimit.fighting || 0)) : null;

    const baseSkillS = skillBonus.shooting || 0;
    const baseSkillF = skillBonus.fighting || 0;
    const perCountS = skillEffect?.shooting || 0;
    const perCountF = skillEffect?.fighting || 0;

    function extractAtkStats(p) {
      const sAdd = getPartEffectStatic(p, 'shooting', machineLevel, enhanceStage, selectedCategory);
      const fAdd = getPartEffectStatic(p, 'fighting', machineLevel, enhanceStage, selectedCategory);
      let sPct = 0, fPct = 0;
      let sDmg = 0, sDmgDec = 0, sDmgOT = 0;
      let mDmg = 0, mDmgDec = 0, mDmgOT = 0;
      let beamSDmg = 0, bulletSDmg = 0;

      if (p.specialEffects) {
        for (let k = 0; k < p.specialEffects.length; k++) {
          const e = p.specialEffects[k];
          if (!e) continue;
          if (e.type === 'shooting_percent') sPct += e.value || 0;
          else if (e.type === 'fighting_percent') fPct += e.value || 0;
          else if (e.type === 'shooting_damage') {
            sDmg += (p.levelEffects?.base?.[e.type]) ? getPartEffectStatic(p, e.type, machineLevel, enhanceStage, selectedCategory) : (e.value || 0);
          } else if (e.type === 'shooting_damage_decrease') {
            sDmgDec += e.value || 0;
          } else if (e.type === 'shooting_damage_overtune') {
            sDmgOT += (p.levelEffects?.base?.[e.type]) ? getPartEffectStatic(p, e.type, machineLevel, enhanceStage, selectedCategory) : (e.value || 0);
          } else if (e.type === 'melee_damage') {
            mDmg += (p.levelEffects?.base?.[e.type]) ? getPartEffectStatic(p, e.type, machineLevel, enhanceStage, selectedCategory) : (e.value || 0);
          } else if (e.type === 'melee_damage_decrease') {
            mDmgDec += e.value || 0;
          } else if (e.type === 'melee_damage_overtune') {
            mDmgOT += (p.levelEffects?.base?.[e.type]) ? getPartEffectStatic(p, e.type, machineLevel, enhanceStage, selectedCategory) : (e.value || 0);
          } else if (e.type === 'beam_shooting_damage') {
            beamSDmg += e.value || 0;
          } else if (e.type === 'bullet_shooting_damage') {
            bulletSDmg += e.value || 0;
          }
        }
      }

      const sLim = p.limitBonus?.shooting || 0;
      const fLim = p.limitBonus?.fighting || 0;
      const catAdv = p.categoryadvantage || 0;
      const sOTRaise = (p.shootingDamageOvertuneMAX != null && p.shootingDamageOvertuneMAX > 10) ? 1 : 0;
      const mOTRaise = (p.meleeDamageOvertuneMAX != null && p.meleeDamageOvertuneMAX > 12) ? 1 : 0;
      const sk = countsExpansionSkill(p, selectedExpansionSkill) ? 1 : 0;
      const sDmgNet = sDmg - sDmgDec + beamSDmg * wBeamS + bulletSDmg * wBulletS;
      const mDmgNet = mDmg - mDmgDec;

      return { sAdd, fAdd, sPct, fPct, sLim, fLim, sDmgNet, mDmgNet, sDmgOT, mDmgOT, catAdv, sOTRaise, mOTRaise, sk };
    }

    // 初期装備集計
    let initSAdd = 0, initFAdd = 0;
    let initSPct = 0, initFPct = 0;
    let initSLim = 0, initFLim = 0;
    let initSDmgNet = 0, initMDmgNet = 0;
    let initSDmgOT = 0, initMDmgOT = 0;
    let initCatAdv = 0;
    let initSOTRaise = 0, initMOTRaise = 0;
    let initSkillCount = 0;

    for (let i = 0; i < currentEquipped.length; i++) {
      const p = currentEquipped[i];
      if (!p) continue;
      const st = extractAtkStats(p);
      initSAdd += st.sAdd;
      initFAdd += st.fAdd;
      initSPct += st.sPct;
      initFPct += st.fPct;
      initSLim += st.sLim;
      initFLim += st.fLim;
      initSDmgNet += st.sDmgNet;
      initMDmgNet += st.mDmgNet;
      initSDmgOT += st.sDmgOT;
      initMDmgOT += st.mDmgOT;
      initCatAdv += st.catAdv;
      initSOTRaise += st.sOTRaise;
      initMOTRaise += st.mOTRaise;
      initSkillCount += st.sk;
    }

    const initExpS = baseSkillS + perCountS * initSkillCount;
    const initExpF = baseSkillF + perCountF * initSkillCount;

    function evalExact(sA, fA, sP, fP, sL, fL, sDN, mDN, sOT, mOT, cAdv, sOTR, mOTR, skAdd) {
      const limS = baseLimS !== null ? (baseLimS + initSLim + sL) : null;
      const limF = baseLimF !== null ? (baseLimF + initFLim + fL) : null;

      const bweS = base.shooting + initExpS + perCountS * skAdd;
      const bweF = base.fighting + initExpF + perCountF * skAdd;

      let totS = Math.min(bweS + getCappedBonus(bweS, initSAdd + sA, limS), limS ?? Infinity);
      let totF = Math.min(bweF + getCappedBonus(bweF, initFAdd + fA, limF), limF ?? Infinity);

      const totSP = initSPct + sP;
      const totFP = initFPct + fP;
      if (totSP > 0) {
        totS = Math.floor(totS * (1 + totSP / 100));
        if (limS !== null) totS = Math.min(totS, limS);
      }
      if (totFP > 0) {
        totF = Math.floor(totF * (1 + totFP / 100));
        if (limF !== null) totF = Math.min(totF, limF);
      }

      const effSOT = Math.min(initSDmgOT + sOT, (initSOTRaise + sOTR) > 0 ? 12 : 10);
      const effMOT = Math.min(initMDmgOT + mOT, (initMOTRaise + mOTR) > 0 ? 15 : 12);

      const baseP =
        wS * ((totS + 100) / 100) * (1 + (initSDmgNet + sDN + effSOT) / 100) +
        wF * ((totF + 100) / 100) * (1 + (initMDmgNet + mDN + effMOT) / 100);
      const catMult = 1 + (initCatAdv + cAdv) * catDmgRatio;
      return baseP * catMult * 100;
    }

    const initVal = evalExact(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    const initUsage = usedShort0 + usedMiddle0 + usedLong0;

    if (maxAddCount <= 0 || totalRatio <= 0) {
      return {
        bestCombination: [...currentEquipped],
        bestValue: initVal,
        minSlotUsage: initUsage,
        stats: { nodes: 1, pruned: 0, candidateCount: 0 }
      };
    }

    const remS0 = slotShort - usedShort0;
    const remM0 = slotMiddle - usedMiddle0;
    const remL0 = slotLong - usedLong0;
    const conflictSets = buildInitialConflictSets(currentEquipped);

    const rawRecords = [];
    for (let i = 0; i < candidates.length; i++) {
      const p = candidates[i];
      if (!p) continue;
      if (hasConflictWithInitial(p, conflictSets.equippedNames, conflictSets.equippedTypes, conflictSets.equippedCTags, conflictSets.equippedETags)) {
        continue;
      }
      const s = p.slot.short || 0;
      const m = p.slot.middle || 0;
      const l = p.slot.long || 0;
      if (s > remS0 || m > remM0 || l > remL0) continue;

      const st = extractAtkStats(p);
      const effSRaw = wS > 0 ? st.sAdd : 0;
      const effFRaw = wF > 0 ? st.fAdd : 0;
      const effSSkill = wS > 0 ? perCountS * st.sk : 0;
      const effFSkill = wF > 0 ? perCountF * st.sk : 0;
      const effSP = wS > 0 ? st.sPct : 0;
      const effFP = wF > 0 ? st.fPct : 0;
      const effSL = wS > 0 ? st.sLim : 0;
      const effFL = wF > 0 ? st.fLim : 0;
      const effSDN = wS > 0 ? st.sDmgNet : 0;
      const effMDN = wF > 0 ? st.mDmgNet : 0;
      const effSOT = wS > 0 ? st.sDmgOT : 0;
      const effMOT = wF > 0 ? st.mDmgOT : 0;
      const effSOTR = wS > 0 ? st.sOTRaise : 0;
      const effMOTR = wF > 0 ? st.mOTRaise : 0;
      const effCatAdv = catDmgRatio > 0 ? st.catAdv : 0;

      // 正の寄与が全くないパーツは不要
      if ((effSRaw + effSSkill) <= 0 && (effFRaw + effFSkill) <= 0 &&
          effSP <= 0 && effFP <= 0 && effSL <= 0 && effFL <= 0 &&
          effSDN <= 0 && effMDN <= 0 && effSOT <= 0 && effMOT <= 0 &&
          effSOTR <= 0 && effMOTR <= 0 && effCatAdv <= 0) {
        continue;
      }

      rawRecords.push({
        part: p,
        s, m, l, tot: s + m + l,
        sAdd: effSRaw, fAdd: effFRaw,
        effS: effSRaw + effSSkill, effF: effFRaw + effFSkill,
        sPct: effSP, fPct: effFP,
        sLim: effSL, fLim: effFL,
        sDmgNet: effSDN, mDmgNet: effMDN,
        sDmgOT: effSOT, mDmgOT: effMOT,
        sOTRaise: effSOTR, mOTRaise: effMOTR,
        catAdv: effCatAdv,
        sk: st.sk,
        type: p.type || null,
        cTags: p.conflictTags || [],
        eTags: p.effectTags || []
      });
    }

    assignCompactMasks(rawRecords);

    const dominatesAtk = (a, b) => {
      if (a.s > b.s || a.m > b.m || a.l > b.l) return false;
      if (a.effS < b.effS || a.effF < b.effF) return false;
      if (initSAdd < 0 && (a.sAdd < b.sAdd || a.sk < b.sk)) return false;
      if (initFAdd < 0 && (a.fAdd < b.fAdd || a.sk < b.sk)) return false;
      if (a.sPct < b.sPct || a.fPct < b.fPct) return false;
      if (a.sLim < b.sLim || a.fLim < b.fLim) return false;
      if (a.sDmgNet < b.sDmgNet || a.mDmgNet < b.mDmgNet) return false;
      if (a.sDmgOT < b.sDmgOT || a.mDmgOT < b.mDmgOT) return false;
      if (a.sOTRaise < b.sOTRaise || a.mOTRaise < b.mOTRaise) return false;
      if (a.catAdv < b.catAdv) return false;
      if ((a.tMask & ~b.tMask) !== 0) return false;
      if ((a.cMask & ~b.cMask) !== 0) return false;
      if ((a.eMask & ~b.eMask) !== 0) return false;
      return true;
    };

    const kept = filterMutuallyExclusiveDominated(rawRecords, dominatesAtk);

    // 乗算・特攻・ダメ増・オバチュ系パーツを先頭に配置して早めに確定させる
    for (let i = 0; i < kept.length; i++) {
      const r = kept[i];
      const estGain =
        wS * (r.effS + r.sPct * 0.8 + Math.max(0, r.sDmgNet) * 1.6 + r.sDmgOT * 1.6) +
        wF * (r.effF + r.fPct * 0.8 + Math.max(0, r.mDmgNet) * 1.6 + r.mDmgOT * 1.6) +
        r.catAdv * catDmgRatio * 150;
      r.heur = estGain / Math.max(0.5, r.tot);
      r.isSpecial = (r.sPct > 0 || r.fPct > 0 || r.sLim > 0 || r.fLim > 0 ||
                     r.catAdv > 0 || r.sDmgNet !== 0 || r.mDmgNet !== 0 ||
                     r.sDmgOT > 0 || r.mDmgOT > 0 || r.sOTRaise > 0 || r.mOTRaise > 0) ? 1 : 0;
    }

    kept.sort((a, b) => {
      if (a.isSpecial !== b.isSpecial) return b.isSpecial - a.isSpecial;
      if (Math.abs(b.heur - a.heur) > 1e-9) return b.heur - a.heur;
      return a.tot - b.tot;
    });

    const N = kept.length;
    if (N === 0) {
      return {
        bestCombination: [...currentEquipped],
        bestValue: initVal,
        minSlotUsage: initUsage,
        stats: { nodes: 1, pruned: 0, candidateCount: 0 }
      };
    }

    const prereqIdx = buildPrerequisiteIndices(kept, dominatesAtk);

    const slotS = new Int16Array(N), slotM = new Int16Array(N), slotL = new Int16Array(N), slotTot = new Int16Array(N);
    const sAddArr = new Float64Array(N), fAddArr = new Float64Array(N);
    const effSArr = new Float64Array(N), effFArr = new Float64Array(N);
    const sPctArr = new Float64Array(N), fPctArr = new Float64Array(N);
    const sLimArr = new Float64Array(N), fLimArr = new Float64Array(N);
    const sDmgNetArr = new Float64Array(N), mDmgNetArr = new Float64Array(N);
    const sDmgOTArr = new Float64Array(N), mDmgOTArr = new Float64Array(N);
    const sOTRaiseArr = new Uint8Array(N), mOTRaiseArr = new Uint8Array(N);
    const catAdvArr = new Float64Array(N);
    const skArr = new Uint8Array(N);
    const tMaskArr = new Int32Array(N), cMaskArr = new Int32Array(N), eMaskArr = new Int32Array(N);

    for (let i = 0; i < N; i++) {
      const r = kept[i];
      slotS[i] = r.s; slotM[i] = r.m; slotL[i] = r.l; slotTot[i] = r.tot;
      sAddArr[i] = r.sAdd; fAddArr[i] = r.fAdd;
      effSArr[i] = r.effS; effFArr[i] = r.effF;
      sPctArr[i] = r.sPct; fPctArr[i] = r.fPct;
      sLimArr[i] = r.sLim; fLimArr[i] = r.fLim;
      sDmgNetArr[i] = r.sDmgNet; mDmgNetArr[i] = r.mDmgNet;
      sDmgOTArr[i] = r.sDmgOT; mDmgOTArr[i] = r.mDmgOT;
      sOTRaiseArr[i] = r.sOTRaise; mOTRaiseArr[i] = r.mOTRaise;
      catAdvArr[i] = r.catAdv;
      skArr[i] = r.sk;
      tMaskArr[i] = r.tMask; cMaskArr[i] = r.cMask; eMaskArr[i] = r.eMask;
    }

    // 共有 typeMask 検出（特殊強化装置 / カテゴリ特攻プログラム）
    let pctSharedMask = -1;
    let catSharedMask = -1;
    for (let i = 0; i < N; i++) {
      if (sPctArr[i] > 0 || fPctArr[i] > 0) {
        pctSharedMask = (pctSharedMask === -1) ? tMaskArr[i] : (pctSharedMask & tMaskArr[i]);
      }
      if (catAdvArr[i] > 0) {
        catSharedMask = (catSharedMask === -1) ? tMaskArr[i] : (catSharedMask & tMaskArr[i]);
      }
    }
    if (pctSharedMask < 0) pctSharedMask = 0;
    if (catSharedMask < 0) catSharedMask = 0;

    const sufMaxSPct = new Int16Array(N + 1);
    const sufMaxFPct = new Int16Array(N + 1);
    const sufMaxSLim = new Int16Array(N + 1);
    const sufMaxFLim = new Int16Array(N + 1);
    const sufMaxCatAdv = new Float64Array(N + 1);
    const sufHasSOTRaise = new Uint8Array(N + 1);
    const sufHasMOTRaise = new Uint8Array(N + 1);

    for (let i = N - 1; i >= 0; i--) {
      sufMaxSPct[i] = pctSharedMask ? Math.max(sufMaxSPct[i + 1], sPctArr[i]) : (sufMaxSPct[i + 1] + Math.max(0, sPctArr[i]));
      sufMaxFPct[i] = pctSharedMask ? Math.max(sufMaxFPct[i + 1], fPctArr[i]) : (sufMaxFPct[i + 1] + Math.max(0, fPctArr[i]));
      sufMaxSLim[i] = sufMaxSLim[i + 1] + Math.max(0, sLimArr[i]);
      sufMaxFLim[i] = sufMaxFLim[i + 1] + Math.max(0, fLimArr[i]);
      sufMaxCatAdv[i] = catSharedMask ? Math.max(sufMaxCatAdv[i + 1], catAdvArr[i]) : (sufMaxCatAdv[i + 1] + Math.max(0, catAdvArr[i]));
      sufHasSOTRaise[i] = sufHasSOTRaise[i + 1] | sOTRaiseArr[i];
      sufHasMOTRaise[i] = sufHasMOTRaise[i + 1] | mOTRaiseArr[i];
    }

    let bestVal = initVal;
    let bestSlotUsage = initUsage;
    let bestPickedIndices = [];

    // ウォームスタート: ビームサーチ（幅 40）
    {
      let beam = [{
        idx: 0, s: usedShort0, m: usedMiddle0, l: usedLong0,
        tM: 0, cM: 0, eM: 0,
        sA: 0, fA: 0, sP: 0, fP: 0, sL: 0, fL: 0,
        sDN: 0, mDN: 0, sOT: 0, mOT: 0, cAdv: 0,
        sOTR: 0, mOTR: 0, sk: 0, picks: []
      }];
      for (let step = 0; step < maxAddCount; step++) {
        const next = [];
        for (let bi = 0; bi < beam.length; bi++) {
          const st = beam[bi];
          for (let i = st.idx; i < N; i++) {
            const ns = st.s + slotS[i], nm = st.m + slotM[i], nl = st.l + slotL[i];
            if (ns > slotShort || nm > slotMiddle || nl > slotLong) continue;
            const tm = tMaskArr[i];
            if (tm && (st.tM & tm)) continue;
            const cm = cMaskArr[i], em = eMaskArr[i];
            if ((cm && (cm & st.eM)) || (em && (em & st.cM))) continue;

            const nSA = st.sA + sAddArr[i], nFA = st.fA + fAddArr[i];
            const nSP = st.sP + sPctArr[i], nFP = st.fP + fPctArr[i];
            const nSL = st.sL + sLimArr[i], nFL = st.fL + fLimArr[i];
            const nSDN = st.sDN + sDmgNetArr[i], nMDN = st.mDN + mDmgNetArr[i];
            const nSOT = st.sOT + sDmgOTArr[i], nMOT = st.mOT + mDmgOTArr[i];
            const nCAdv = st.cAdv + catAdvArr[i];
            const nSOTR = st.sOTR + sOTRaiseArr[i], nMOTR = st.mOTR + mOTRaiseArr[i];
            const nSk = st.sk + skArr[i];

            const score = evalExact(nSA, nFA, nSP, nFP, nSL, nFL, nSDN, nMDN, nSOT, nMOT, nCAdv, nSOTR, nMOTR, nSk);
            const usage = ns + nm + nl;
            if (score > bestVal || (score === bestVal && usage < bestSlotUsage)) {
              bestVal = score;
              bestSlotUsage = usage;
              bestPickedIndices = st.picks.concat(i);
            }
            next.push({
              idx: i + 1, s: ns, m: nm, l: nl,
              tM: st.tM | tm, cM: st.cM | cm, eM: st.eM | em,
              sA: nSA, fA: nFA, sP: nSP, fP: nFP, sL: nSL, fL: nFL,
              sDN: nSDN, mDN: nMDN, sOT: nSOT, mOT: nMOT, cAdv: nCAdv,
              sOTR: nSOTR, mOTR: nMOTR, sk: nSk, score, picks: st.picks.concat(i)
            });
          }
        }
        if (next.length === 0) break;
        next.sort((a, b) => b.score - a.score);
        beam = next.slice(0, 40);
      }
    }

    const candVal = new Float64Array(N);
    const candOrigIdx = new Int16Array(N);
    const kValBuf = new Float64Array(N);
    const kCostBuf = new Float64Array(N);
    const orderBuf = new Int16Array(N);
    const densBuf = new Float64Array(N);
    const picked = new Uint8Array(N);
    const canPickTmp = new Uint8Array(N);
    const curPickStack = new Int16Array(maxAddCount);

    const ubStartS = base.shooting + initExpS + Math.max(0, initSAdd);
    const ubStartF = base.fighting + initExpF + Math.max(0, initFAdd);
    const safeStartS = initSAdd < 0 ? ubStartS : (base.shooting + initExpS + initSAdd);
    const safeStartF = initFAdd < 0 ? ubStartF : (base.fighting + initExpF + initFAdd);

    let nodes = 0;
    let pruned = 0;

    function canPrune(
      start, remK, remS, remM, remL, uT, cC, cE,
      sA, fA, sP, fP, sL, fL, sDN, mDN, sOT, mOT, cAdv, sOTR, mOTR, skAdd
    ) {
      const addSPctMax = (pctSharedMask && (uT & pctSharedMask)) ? 0 : sufMaxSPct[start];
      const addFPctMax = (pctSharedMask && (uT & pctSharedMask)) ? 0 : sufMaxFPct[start];
      const addCatAdvMax = (catSharedMask && (uT & catSharedMask)) ? 0 : sufMaxCatAdv[start];
      const addSLimMax = sufMaxSLim[start];
      const addFLimMax = sufMaxFLim[start];

      const maxSMult = 1 + (initSPct + sP + addSPctMax) / 100;
      const maxFMult = 1 + (initFPct + fP + addFPctMax) / 100;
      const maxLimS = baseLimS !== null ? (baseLimS + initSLim + sL + addSLimMax) : Infinity;
      const maxLimF = baseLimF !== null ? (baseLimF + initFLim + fL + addFLimMax) : Infinity;

      const curRawS = safeStartS + perCountS * skAdd + sA;
      const curRawF = safeStartF + perCountF * skAdd + fA;
      const s0 = Math.min(maxLimS, curRawS * maxSMult);
      const f0 = Math.min(maxLimF, curRawF * maxFMult);
      const headS = Math.max(0, maxLimS - s0);
      const headF = Math.max(0, maxLimF - f0);

      const maxSOTCap = ((initSOTRaise + sOTR) > 0 || sufHasSOTRaise[start]) ? 12 : 10;
      const maxMOTCap = ((initMOTRaise + mOTR) > 0 || sufHasMOTRaise[start]) ? 15 : 12;
      const curSOT = Math.min(initSDmgOT + sOT, maxSOTCap);
      const curMOT = Math.min(initMDmgOT + mOT, maxMOTCap);
      const headSOT = Math.max(0, maxSOTCap - curSOT);
      const headMOT = Math.max(0, maxMOTCap - curMOT);

      const dS0 = 1 + (initSDmgNet + sDN + curSOT) / 100;
      const dF0 = 1 + (initMDmgNet + mDN + curMOT) / 100;
      const m0 = 1 + (initCatAdv + cAdv) * catDmgRatio;
      const maxCatMult = 1 + (initCatAdv + cAdv + addCatAdvMax) * catDmgRatio;

      // 1パス目: 実行可能な残余候補を収集し、各成分の総和上界を集計
      let feasCount = 0;
      let sumEffS = 0, sumEffF = 0;
      let sumPosSDmg = 0, sumPosMDmg = 0;
      let sumSOT = 0, sumMOT = 0;
      let sumCatAdv = 0;

      for (let i = start; i < N; i++) {
        canPickTmp[i] = 0;
        if (slotS[i] > remS || slotM[i] > remM || slotL[i] > remL) continue;
        const tm = tMaskArr[i];
        if (tm && (uT & tm)) continue;
        if ((cMaskArr[i] && (cMaskArr[i] & cE)) || (eMaskArr[i] && (eMaskArr[i] & cC))) continue;
        const pr = prereqIdx[i];
        if (pr >= 0 && (pr < start ? !picked[pr] : !canPickTmp[pr])) continue;
        canPickTmp[i] = 1;
        candOrigIdx[feasCount++] = i;

        if (effSArr[i] > 0) sumEffS += effSArr[i];
        if (effFArr[i] > 0) sumEffF += effFArr[i];
        if (sDmgNetArr[i] > 0) sumPosSDmg += sDmgNetArr[i];
        if (mDmgNetArr[i] > 0) sumPosMDmg += mDmgNetArr[i];
        if (sDmgOTArr[i] > 0) sumSOT += sDmgOTArr[i];
        if (mDmgOTArr[i] > 0) sumMOT += mDmgOTArr[i];
        if (catAdvArr[i] > 0) {
          sumCatAdv = catSharedMask ? Math.max(sumCatAdv, catAdvArr[i]) : (sumCatAdv + catAdvArr[i]);
        }
      }

      const effMaxCatMult = Math.min(maxCatMult, 1 + (initCatAdv + cAdv + sumCatAdv) * catDmgRatio);
      const maxDS = dS0 + (sumPosSDmg + Math.min(headSOT, sumSOT)) / 100;
      const maxDF = dF0 + (sumPosMDmg + Math.min(headMOT, sumMOT)) / 100;
      const maxS = Math.min(maxLimS, s0 + sumEffS * maxSMult);
      const maxF = Math.min(maxLimF, f0 + sumEffF * maxFMult);

      // O(N) 集約上界
      const aggUB = 100 * effMaxCatMult * (
        wS * ((maxS + 100) / 100) * maxDS +
        wF * ((maxF + 100) / 100) * maxDF
      );
      if (aggUB < bestVal - EPS) return true;

      // 厳密線形化上界:
      // X*Y <= X0*Y0 + Ymax*dX + X0*dY, かつ B*M <= B0*M0 + Mmax*dB + B0*dM
      const xS0 = (s0 + 100) / 100;
      const xF0 = (f0 + 100) / 100;
      const b0 = wS * xS0 * dS0 + wF * xF0 * dF0;
      const baseScore0 = 100 * b0 * m0;
      const needed = bestVal - baseScore0;
      if (needed <= EPS) return false;

      const cS = 100 * effMaxCatMult * wS * maxDS / 100;
      const cF = 100 * effMaxCatMult * wF * maxDF / 100;
      const cSDmg = 100 * effMaxCatMult * wS * xS0 / 100;
      const cMDmg = 100 * effMaxCatMult * wF * xF0 / 100;
      const cCat = 100 * b0 * catDmgRatio;

      let cnt = 0;
      let totalPosVal = 0;
      for (let k = 0; k < feasCount; k++) {
        const i = candOrigIdx[k];
        let v = 0;
        if (headS > 0 && effSArr[i] > 0) {
          v += cS * Math.min(headS, effSArr[i] * maxSMult);
        }
        if (headF > 0 && effFArr[i] > 0) {
          v += cF * Math.min(headF, effFArr[i] * maxFMult);
        }
        if (sDmgNetArr[i] > 0) v += cSDmg * sDmgNetArr[i];
        if (headSOT > 0 && sDmgOTArr[i] > 0) v += cSDmg * Math.min(headSOT, sDmgOTArr[i]);
        if (mDmgNetArr[i] > 0) v += cMDmg * mDmgNetArr[i];
        if (headMOT > 0 && mDmgOTArr[i] > 0) v += cMDmg * Math.min(headMOT, mDmgOTArr[i]);
        if (catAdvArr[i] > 0) v += cCat * catAdvArr[i];

        if (v > 0) {
          candVal[cnt] = v;
          candOrigIdx[cnt] = i;
          totalPosVal += v;
          cnt++;
        }
      }

      const threshold = needed - EPS;
      if (totalPosVal < threshold) return true;
      if (topKSumLessThan(candVal, cnt, remK, threshold)) return true;

      if (checkSlotKnapsackPrune(
        candVal, candOrigIdx, cnt,
        slotS, slotM, slotL, slotTot,
        remS, remM, remL,
        threshold,
        kValBuf, kCostBuf, orderBuf, densBuf
      )) {
        return true;
      }

      return false;
    }

    function dfs(
      start, depth, uS, uM, uL, uT, cC, cE,
      sA, fA, sP, fP, sL, fL, sDN, mDN, sOT, mOT, cAdv, sOTR, mOTR, skAdd
    ) {
      nodes++;
      const val = evalExact(sA, fA, sP, fP, sL, fL, sDN, mDN, sOT, mOT, cAdv, sOTR, mOTR, skAdd);
      const usage = uS + uM + uL;
      if (val > bestVal || (val === bestVal && usage < bestSlotUsage)) {
        bestVal = val;
        bestSlotUsage = usage;
        bestPickedIndices = Array.from(curPickStack.subarray(0, depth));
      }

      const remK = maxAddCount - depth;
      if (remK <= 0 || start >= N) return;

      const remS = slotShort - uS;
      const remM = slotMiddle - uM;
      const remL = slotLong - uL;
      if (canPrune(
        start, remK, remS, remM, remL, uT, cC, cE,
        sA, fA, sP, fP, sL, fL, sDN, mDN, sOT, mOT, cAdv, sOTR, mOTR, skAdd
      )) {
        pruned++;
        return;
      }

      for (let i = start; i < N; i++) {
        const ns = uS + slotS[i];
        const nm = uM + slotM[i];
        const nl = uL + slotL[i];
        if (ns > slotShort || nm > slotMiddle || nl > slotLong) continue;

        const tm = tMaskArr[i];
        if (tm && (uT & tm)) continue;

        const cm = cMaskArr[i];
        const em = eMaskArr[i];
        if ((cm && (cm & cE)) || (em && (em & cC))) continue;

        const pr = prereqIdx[i];
        if (pr >= 0 && !picked[pr]) continue;

        picked[i] = 1;
        curPickStack[depth] = i;
        dfs(
          i + 1, depth + 1, ns, nm, nl, uT | tm, cC | cm, cE | em,
          sA + sAddArr[i], fA + fAddArr[i],
          sP + sPctArr[i], fP + fPctArr[i],
          sL + sLimArr[i], fL + fLimArr[i],
          sDN + sDmgNetArr[i], mDN + mDmgNetArr[i],
          sOT + sDmgOTArr[i], mOT + mDmgOTArr[i],
          cAdv + catAdvArr[i],
          sOTR + sOTRaiseArr[i], mOTR + mOTRaiseArr[i],
          skAdd + skArr[i]
        );
        picked[i] = 0;
      }
    }

    dfs(0, 0, usedShort0, usedMiddle0, usedLong0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);

    const bestCombination = [...currentEquipped];
    for (let k = 0; k < bestPickedIndices.length; k++) {
      bestCombination[emptyPositions[k]] = kept[bestPickedIndices[k]].part;
    }

    return {
      bestCombination,
      bestValue: bestVal,
      minSlotUsage: bestSlotUsage,
      stats: { nodes, pruned, candidateCount: N }
    };
  }

  // =========================================================================
  // 3. スラスター最大化（Exact Branch & Bound）
  // =========================================================================
  function maximizeThruster(params) {
    const {
      candidates,
      currentEquipped,
      slots, // { short, middle, long }
      used,  // { short, middle, long }
      baseThruster,
      selectedExpansionSkill,
      baseLimits,
      machineLevel,
      enhanceStage,
      selectedCategory
    } = params;

    const slotShort = slots.short || 0;
    const slotMiddle = slots.middle || 0;
    const slotLong = slots.long || 0;
    const usedShort0 = used.short || 0;
    const usedMiddle0 = used.middle || 0;
    const usedLong0 = used.long || 0;

    const emptyPositions = [];
    let initialNonNullCount = 0;
    for (let i = 0; i < currentEquipped.length; i++) {
      if (currentEquipped[i] == null) emptyPositions.push(i);
      else initialNonNullCount++;
    }
    const maxAddCount = Math.max(0, Math.min(emptyPositions.length, 8 - initialNonNullCount));

    const skillEffect = selectedExpansionSkill?.effect || null;
    const skillBonus = selectedExpansionSkill?.bonus || {};
    const skillLimit = selectedExpansionSkill?.limit || {};

    const baseLimThr = (baseLimits.thruster ?? null) !== null ? (baseLimits.thruster + (skillLimit.thruster || 0)) : null;
    const baseSkillThr = skillBonus.thruster || 0;
    const perCountThr = skillEffect?.thruster || 0;

    let initThrAdd = 0;
    let initThrLim = 0;
    let initSkillCount = 0;
    for (let i = 0; i < currentEquipped.length; i++) {
      const p = currentEquipped[i];
      if (!p) continue;
      initThrAdd += getPartEffectStatic(p, 'thruster', machineLevel, enhanceStage, selectedCategory);
      initThrLim += p.limitBonus?.thruster || 0;
      if (countsExpansionSkill(p, selectedExpansionSkill)) initSkillCount++;
    }

    const initExpThr = baseSkillThr + perCountThr * initSkillCount;

    function evalExact(tAdd, tLim, skAdd) {
      const lim = baseLimThr !== null ? (baseLimThr + initThrLim + tLim) : null;
      const bwe = baseThruster + initExpThr + perCountThr * skAdd;
      const bonus = getCappedBonus(bwe, initThrAdd + tAdd, lim);
      return Math.min(bwe + bonus, lim ?? Infinity);
    }

    const initVal = evalExact(0, 0, 0);
    const initUsage = usedShort0 + usedMiddle0 + usedLong0;

    if (maxAddCount <= 0) {
      return {
        bestCombination: [...currentEquipped],
        bestValue: initVal,
        minSlotUsage: initUsage,
        stats: { nodes: 1, pruned: 0, candidateCount: 0 }
      };
    }

    const remS0 = slotShort - usedShort0;
    const remM0 = slotMiddle - usedMiddle0;
    const remL0 = slotLong - usedLong0;
    const conflictSets = buildInitialConflictSets(currentEquipped);

    const rawRecords = [];
    for (let i = 0; i < candidates.length; i++) {
      const p = candidates[i];
      if (!p) continue;
      if (hasConflictWithInitial(p, conflictSets.equippedNames, conflictSets.equippedTypes, conflictSets.equippedCTags, conflictSets.equippedETags)) {
        continue;
      }
      const s = p.slot.short || 0;
      const m = p.slot.middle || 0;
      const l = p.slot.long || 0;
      if (s > remS0 || m > remM0 || l > remL0) continue;

      const tAdd = getPartEffectStatic(p, 'thruster', machineLevel, enhanceStage, selectedCategory);
      const tLim = p.limitBonus?.thruster || 0;
      const sk = countsExpansionSkill(p, selectedExpansionSkill) ? 1 : 0;
      const effThr = tAdd + perCountThr * sk;

      if (effThr <= 0 && tLim <= 0) continue;

      rawRecords.push({
        part: p,
        s, m, l, tot: s + m + l,
        tAdd, effThr, tLim, sk,
        type: p.type || null,
        cTags: p.conflictTags || [],
        eTags: p.effectTags || []
      });
    }

    assignCompactMasks(rawRecords);

    const dominatesThr = (a, b) => {
      if (a.s > b.s || a.m > b.m || a.l > b.l) return false;
      if (a.effThr < b.effThr || a.tLim < b.tLim) return false;
      if (initThrAdd < 0 && (a.tAdd < b.tAdd || a.sk < b.sk)) return false;
      if ((a.tMask & ~b.tMask) !== 0) return false;
      if ((a.cMask & ~b.cMask) !== 0) return false;
      if ((a.eMask & ~b.eMask) !== 0) return false;
      return true;
    };

    const kept = filterMutuallyExclusiveDominated(rawRecords, dominatesThr);

    kept.sort((a, b) => {
      const aSp = a.tLim > 0 ? 1 : 0;
      const bSp = b.tLim > 0 ? 1 : 0;
      if (aSp !== bSp) return bSp - aSp;
      const da = a.effThr / Math.max(0.5, a.tot);
      const db = b.effThr / Math.max(0.5, b.tot);
      if (Math.abs(db - da) > 1e-9) return db - da;
      return a.tot - b.tot;
    });

    const N = kept.length;
    if (N === 0) {
      return {
        bestCombination: [...currentEquipped],
        bestValue: initVal,
        minSlotUsage: initUsage,
        stats: { nodes: 1, pruned: 0, candidateCount: 0 }
      };
    }

    const prereqIdx = buildPrerequisiteIndices(kept, dominatesThr);

    const slotS = new Int16Array(N), slotM = new Int16Array(N), slotL = new Int16Array(N), slotTot = new Int16Array(N);
    const tAddArr = new Float64Array(N), effThrArr = new Float64Array(N), tLimArr = new Float64Array(N);
    const skArr = new Uint8Array(N);
    const tMaskArr = new Int32Array(N), cMaskArr = new Int32Array(N), eMaskArr = new Int32Array(N);
    let allIntThr = Number.isInteger(baseThruster) && Number.isInteger(initExpThr) && Number.isInteger(initThrAdd) && Number.isInteger(perCountThr);
    for (let i = 0; i < N; i++) {
      const r = kept[i];
      slotS[i] = r.s; slotM[i] = r.m; slotL[i] = r.l; slotTot[i] = r.tot;
      tAddArr[i] = r.tAdd; effThrArr[i] = r.effThr; tLimArr[i] = r.tLim;
      if (!Number.isInteger(r.effThr) || !Number.isInteger(r.tLim)) allIntThr = false;
      skArr[i] = r.sk;
      tMaskArr[i] = r.tMask; cMaskArr[i] = r.cMask; eMaskArr[i] = r.eMask;
    }

    const sufMaxLim = new Float64Array(N + 1);
    for (let i = N - 1; i >= 0; i--) {
      sufMaxLim[i] = sufMaxLim[i + 1] + Math.max(0, tLimArr[i]);
    }
    const strictThrStep = allIntThr ? 1 : 1e-6;

    let bestVal = initVal;
    let bestSlotUsage = initUsage;
    let bestPickedIndices = [];

    // ウォームスタート: ビームサーチ（幅 32）
    {
      let beam = [{ idx: 0, s: usedShort0, m: usedMiddle0, l: usedLong0, tM: 0, cM: 0, eM: 0, tA: 0, tL: 0, sk: 0, picks: [] }];
      for (let step = 0; step < maxAddCount; step++) {
        const next = [];
        for (let bi = 0; bi < beam.length; bi++) {
          const st = beam[bi];
          for (let i = st.idx; i < N; i++) {
            const ns = st.s + slotS[i], nm = st.m + slotM[i], nl = st.l + slotL[i];
            if (ns > slotShort || nm > slotMiddle || nl > slotLong) continue;
            const tm = tMaskArr[i];
            if (tm && (st.tM & tm)) continue;
            const cm = cMaskArr[i], em = eMaskArr[i];
            if ((cm && (cm & st.eM)) || (em && (em & st.cM))) continue;
            const nTA = st.tA + tAddArr[i], nTL = st.tL + tLimArr[i], nSk = st.sk + skArr[i];
            const score = evalExact(nTA, nTL, nSk);
            const usage = ns + nm + nl;
            if (score > bestVal || (score === bestVal && usage < bestSlotUsage)) {
              bestVal = score;
              bestSlotUsage = usage;
              bestPickedIndices = st.picks.concat(i);
            }
            next.push({
              idx: i + 1, s: ns, m: nm, l: nl,
              tM: st.tM | tm, cM: st.cM | cm, eM: st.eM | em,
              tA: nTA, tL: nTL, sk: nSk, score, usage, picks: st.picks.concat(i)
            });
          }
        }
        if (next.length === 0) break;
        next.sort((a, b) => (b.score !== a.score) ? (b.score - a.score) : (a.usage - b.usage));
        beam = next.slice(0, 32);
      }
    }

    const candVal = new Float64Array(N);
    const candOrigIdx = new Int16Array(N);
    const kValBuf = new Float64Array(N);
    const kCostBuf = new Float64Array(N);
    const orderBuf = new Int16Array(N);
    const densBuf = new Float64Array(N);
    const picked = new Uint8Array(N);
    const canPickTmp = new Uint8Array(N);
    const curPickStack = new Int16Array(maxAddCount);

    const safeStartThr = baseThruster + initExpThr + (initThrAdd < 0 ? 0 : initThrAdd);

    let nodes = 0;
    let pruned = 0;

    function canPrune(start, remK, remS, remM, remL, uT, cC, cE, usage, curVal, tA, tL, skAdd) {
      const maxLim = baseLimThr !== null ? (baseLimThr + initThrLim + tL + sufMaxLim[start]) : Infinity;

      // すでに到達可能な最大上限に達している場合、これ以上追加しても値は増えずスロットだけ増える
      if (curVal >= maxLim) return true;

      // 現在のスロット使用量が既に暫定最適の最小スロット以上なら、同点では勝てず厳密に上回る必要がある
      const mustBeatStrictly = usage >= bestSlotUsage;
      if (maxLim < bestVal || (mustBeatStrictly && maxLim <= bestVal)) return true;

      const curRaw = Math.min(maxLim, safeStartThr + perCountThr * skAdd + tA);
      const target = mustBeatStrictly ? (bestVal + strictThrStep) : bestVal;
      const needed = target - curRaw;
      if (needed <= 0) return false;

      const head = Math.max(0, maxLim - curRaw);
      let cnt = 0;
      let totalPosVal = 0;
      for (let i = start; i < N; i++) {
        canPickTmp[i] = 0;
        if (slotS[i] > remS || slotM[i] > remM || slotL[i] > remL) continue;
        const tm = tMaskArr[i];
        if (tm && (uT & tm)) continue;
        if ((cMaskArr[i] && (cMaskArr[i] & cE)) || (eMaskArr[i] && (eMaskArr[i] & cC))) continue;
        const pr = prereqIdx[i];
        if (pr >= 0 && (pr < start ? !picked[pr] : !canPickTmp[pr])) continue;
        canPickTmp[i] = 1;

        const v = Math.min(head, effThrArr[i]);
        if (v > 0) {
          candVal[cnt] = v;
          candOrigIdx[cnt] = i;
          totalPosVal += v;
          cnt++;
        }
      }

      const threshold = needed - EPS;
      if (totalPosVal < threshold) return true;
      if (topKSumLessThan(candVal, cnt, remK, threshold)) return true;

      // スロット予算も「同点なら bestSlotUsage - 1 までしか意味がない」でさらに絞れる
      const maxAllowableRemTot = (target === bestVal && bestSlotUsage < Infinity)
        ? Math.min(remS + remM + remL, Math.max(0, bestSlotUsage - 1 - usage))
        : (remS + remM + remL);
      // ただし target < maxLim の場合はより高いスコアを狙えるため、厳密性のため通常スロットでチェック
      if (checkSlotKnapsackPrune(
        candVal, candOrigIdx, cnt,
        slotS, slotM, slotL, slotTot,
        remS, remM, remL,
        threshold,
        kValBuf, kCostBuf, orderBuf, densBuf
      )) {
        return true;
      }
      // もし上限でも bestVal しか狙えないなら、スロット使用量 < bestSlotUsage が必須条件になる
      if (maxLim <= bestVal && maxAllowableRemTot < (remS + remM + remL)) {
        let freeVal = 0, mCnt = 0;
        for (let k = 0; k < cnt; k++) {
          const idx = candOrigIdx[k];
          const t = slotTot[idx];
          if (t <= 0) freeVal += candVal[k];
          else { kValBuf[mCnt] = candVal[k]; kCostBuf[mCnt] = t; mCnt++; }
        }
        if (fractionalKnapsackBelow(kValBuf, kCostBuf, mCnt, maxAllowableRemTot, freeVal, threshold, orderBuf, densBuf)) {
          return true;
        }
      }

      return false;
    }

    function dfs(start, depth, uS, uM, uL, uT, cC, cE, tA, tL, skAdd) {
      nodes++;
      const val = evalExact(tA, tL, skAdd);
      const usage = uS + uM + uL;
      if (val > bestVal || (val === bestVal && usage < bestSlotUsage)) {
        bestVal = val;
        bestSlotUsage = usage;
        bestPickedIndices = Array.from(curPickStack.subarray(0, depth));
      }

      const remK = maxAddCount - depth;
      if (remK <= 0 || start >= N) return;

      const remS = slotShort - uS;
      const remM = slotMiddle - uM;
      const remL = slotLong - uL;
      if (canPrune(start, remK, remS, remM, remL, uT, cC, cE, usage, val, tA, tL, skAdd)) {
        pruned++;
        return;
      }

      for (let i = start; i < N; i++) {
        const ns = uS + slotS[i];
        const nm = uM + slotM[i];
        const nl = uL + slotL[i];
        if (ns > slotShort || nm > slotMiddle || nl > slotLong) continue;

        const tm = tMaskArr[i];
        if (tm && (uT & tm)) continue;

        const cm = cMaskArr[i];
        const em = eMaskArr[i];
        if ((cm && (cm & cE)) || (em && (em & cC))) continue;

        const pr = prereqIdx[i];
        if (pr >= 0 && !picked[pr]) continue;

        picked[i] = 1;
        curPickStack[depth] = i;
        dfs(
          i + 1, depth + 1, ns, nm, nl, uT | tm, cC | cm, cE | em,
          tA + tAddArr[i], tL + tLimArr[i], skAdd + skArr[i]
        );
        picked[i] = 0;
      }
    }

    dfs(0, 0, usedShort0, usedMiddle0, usedLong0, 0, 0, 0, 0, 0, 0);

    const bestCombination = [...currentEquipped];
    for (let k = 0; k < bestPickedIndices.length; k++) {
      bestCombination[emptyPositions[k]] = kept[bestPickedIndices[k]].part;
    }

    return {
      bestCombination,
      bestValue: bestVal,
      minSlotUsage: bestSlotUsage,
      stats: { nodes, pruned, candidateCount: N }
    };
  }

  return {
    getCappedBonus,
    getPartEffectStatic,
    maximizeDurability,
    maximizePower,
    maximizeThruster
  };
}));
