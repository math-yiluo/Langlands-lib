import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairAnalytic

/-! Cancellation of the scalar divisors in a real induced-block swap and its reverse. -/

noncomputable section

open scoped Classical Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair RealInducedSwapIntegralNormalization
open Filter

/-- The vanishing multiplicity of the reciprocal real Gamma function. -/
def realGammaZeroOrder (a : ℂ) : ℕ := if gammaReal.IsPole a then 1 else 0

private theorem realGammaZeroOrder_int (n : ℤ) :
    (realGammaZeroOrder (n : ℂ) : ℤ) = if n ≤ 0 ∧ n % 2 = 0 then 1 else 0 := by
  have hp : gammaReal.IsPole (n : ℂ) ↔ n ≤ 0 ∧ n % 2 = 0 := by
    rw [gammaReal_isPole]
    constructor
    · rintro ⟨r, hr⟩
      have hr' : n = -(2 * (r : ℤ)) := by exact_mod_cast hr
      omega
    · rintro ⟨hn, he⟩
      let r := (-(n / 2)).toNat
      have hr : (r : ℤ) = -(n / 2) := Int.toNat_of_nonneg (by omega)
      exact ⟨r, by exact_mod_cast (show n = -(2 * (r : ℤ)) by omega)⟩
  by_cases hn : n ≤ 0 ∧ n % 2 = 0 <;> simp [realGammaZeroOrder, hp, hn]

private theorem realGammaZeroOrder_half_odd {t : ℤ} (ht : t % 2 ≠ 0) (ε : ℤ) :
    realGammaZeroOrder ((t : ℂ) / 2 + (ε : ℂ)) = 0 := by
  unfold realGammaZeroOrder
  apply ite_eq_right
  intro hp
  obtain ⟨r, hr⟩ := (gammaReal_isPole _).mp hp
  have h : (t : ℂ) + 2 * (ε : ℂ) = -(4 * (r : ℂ)) := by linear_combination 2 * hr
  have h' : t + 2 * ε = -(4 * (r : ℤ)) := by exact_mod_cast h
  omega

theorem realGammaZeroOrder_of_im_ne {a : ℂ} (ha : a.im ≠ 0) :
    realGammaZeroOrder a = 0 := by
  unfold realGammaZeroOrder
  apply ite_eq_right
  intro hp
  obtain ⟨r, hr⟩ := (gammaReal_isPole _).mp hp
  apply ha
  simpa using congrArg Complex.im hr

/-- The change in the sum of the reciprocal Gamma orders at opposite gaps when
both arguments are translated by one. -/
def realGammaSymmetricShiftOrder (gap : ℂ) (ε : ℤ) : ℤ :=
  (realGammaZeroOrder (gap + (ε : ℂ) + 1) : ℤ) +
    (realGammaZeroOrder (-gap + (ε : ℂ) + 1) : ℤ) -
    (realGammaZeroOrder (gap + (ε : ℂ)) : ℤ) -
    (realGammaZeroOrder (-gap + (ε : ℂ)) : ℤ)

private theorem realGammaSymmetricShiftOrder_neg (gap : ℂ) (ε : ℤ) :
    realGammaSymmetricShiftOrder (-gap) ε = realGammaSymmetricShiftOrder gap ε := by
  simp only [realGammaSymmetricShiftOrder, neg_neg]
  ring

private theorem realGammaSymmetricShiftOrder_int (t ε : ℤ) (hε : ε = 0 ∨ ε = 1) :
    realGammaSymmetricShiftOrder (t : ℂ) ε =
      if t = 0 then (if ε = 0 then -2 else 0) else
        if t % 2 = ε then -1 else 1 := by
  have h (a b : ℤ) := realGammaZeroOrder_int (a + b)
  have hs (a b : ℤ) := realGammaZeroOrder_int (a + b + 1)
  simp only [Int.cast_add] at h
  simp only [Int.cast_add, Int.cast_one] at hs
  simp only [realGammaSymmetricShiftOrder, ← Int.cast_neg, hs, h]
  rcases hε with rfl | rfl <;> split_ifs <;> omega

/-- At opposite half-integer gaps the order change depends on integrality, parity,
and whether the gap is zero. -/
theorem realGammaSymmetricShiftOrder_half (t ε : ℤ) (hε : ε = 0 ∨ ε = 1) :
    realGammaSymmetricShiftOrder ((t : ℂ) / 2) ε =
      if t % 2 ≠ 0 then 0 else
        if t = 0 then (if ε = 0 then -2 else 0) else
          if (t / 2) % 2 = ε then -1 else 1 := by
  by_cases ht : t % 2 = 0
  · have hcast : (t : ℂ) = ((t / 2 : ℤ) : ℂ) * 2 := by
      exact_mod_cast (show t = (t / 2) * 2 by omega)
    have hgap : (t : ℂ) / 2 = ((t / 2 : ℤ) : ℂ) := by rw [hcast]; ring
    have hzero : t / 2 = 0 ↔ t = 0 := by omega
    rw [hgap, realGammaSymmetricShiftOrder_int _ _ hε]
    simp [ht, hzero]
  · have hnt : (-t) % 2 ≠ 0 := by omega
    have hneg : -((t : ℂ) / 2) = ((-t : ℤ) : ℂ) / 2 := by push_cast; ring
    have hs (s : ℤ) (hodd : s % 2 ≠ 0) :
        realGammaZeroOrder ((s : ℂ) / 2 + (ε : ℂ) + 1) = 0 := by
      simpa only [Int.cast_add, Int.cast_one, add_assoc] using
        realGammaZeroOrder_half_odd hodd (ε + 1)
    rw [realGammaSymmetricShiftOrder, hneg, hs t ht, hs (-t) hnt,
      realGammaZeroOrder_half_odd ht, realGammaZeroOrder_half_odd hnt, ite_eq_left ht]
    simp

private def pairGammaOrder (d e : ComplexCharacterData) (k : ℂ) : ℕ :=
  ∑ i : Fin 4, realGammaZeroOrder (realInducedPairGammaArguments d e i + k)

private def pairGammaShiftOrder (d e : ComplexCharacterData) : ℤ :=
  (pairGammaOrder d e 1 : ℤ) - (pairGammaOrder d e 0 : ℤ)

private def crossingGammaShiftOrder (x y : RealCharacterData) : ℤ :=
  (realGammaZeroOrder (realCharacterGammaArgument x y + 1) : ℤ) -
    (realGammaZeroOrder (realCharacterGammaArgument x y) : ℤ)

private theorem crossingGammaShiftOrder_add (x y : RealCharacterData) :
    crossingGammaShiftOrder x y + crossingGammaShiftOrder y x =
      realGammaSymmetricShiftOrder (x.exponent - y.exponent) (pairParity y x) := by
  have h : realCharacterGammaArgument y x =
      -(x.exponent - y.exponent) + (pairParity y x : ℂ) := by
    rw [realCharacterGammaArgument, RealInducedSwapGeneric.pairParity_comm x y]
    ring
  simp only [crossingGammaShiftOrder, h, realGammaSymmetricShiftOrder]
  rw [realCharacterGammaArgument]
  ring

private theorem pairGammaShiftOrder_four (d e : ComplexCharacterData) :
    pairGammaShiftOrder d e =
      crossingGammaShiftOrder (chB d) (chA e) + crossingGammaShiftOrder (chA d) (chA e) +
        crossingGammaShiftOrder (chB d) (chB e) + crossingGammaShiftOrder (chA d) (chB e) := by
  simp [pairGammaShiftOrder, pairGammaOrder, Fin.sum_univ_four, realInducedPairGammaArguments,
    crossingGammaShiftOrder]
  ring

private theorem pairGammaShiftOrder_of_im_ne (d e : ComplexCharacterData)
    (h : (d.exponent - e.exponent).im ≠ 0) : pairGammaShiftOrder d e = 0 := by
  have horder (k : ℤ) : pairGammaOrder d e (k : ℂ) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => realGammaZeroOrder_of_im_ne ?_)
    convert h using 1
    fin_cases i <;>
      simp [realInducedPairGammaArguments, realCharacterGammaArgument, chA_exponent,
        chB_exponent, Complex.add_im, Complex.sub_im, Complex.div_ofNat_im]
  simpa [pairGammaShiftOrder] using
    sub_eq_zero.mpr (congrArg (fun n : ℕ => (n : ℤ)) ((horder 1).trans (horder 0).symm))

private theorem fourGapOrder (p q : ℤ) (hp : 0 < p) (hq : 0 < q) :
    realGammaSymmetricShiftOrder (((p + q : ℤ) : ℂ) / 2) ((q + 1) % 2) +
      realGammaSymmetricShiftOrder (((p + q : ℤ) : ℂ) / 2) ((p + 1) % 2) +
      realGammaSymmetricShiftOrder (((p - q : ℤ) : ℂ) / 2) ((p + q) % 2) +
      realGammaSymmetricShiftOrder (((p - q : ℤ) : ℂ) / 2) 0 =
        if p = q then -2 else 0 := by
  rw [realGammaSymmetricShiftOrder_half _ _ (by omega),
    realGammaSymmetricShiftOrder_half _ _ (by omega),
    realGammaSymmetricShiftOrder_half _ _ (by omega),
    realGammaSymmetricShiftOrder_half _ _ (by omega)]
  by_cases hpq : (p + q) % 2 = 0
  · have hdiff : (p - q) % 2 = 0 := by omega
    have hne : p + q ≠ 0 := by omega
    have hpar : (p + 1) % 2 = (q + 1) % 2 := by omega
    have hmatch : (p + q) / 2 % 2 = (q + 1) % 2 ↔ (p - q) / 2 % 2 ≠ 0 := by omega
    simp only [hpq, hdiff, hne, hpar, hmatch, ne_eq, not_true_eq_false, ite_false, ite_true]
    split_ifs <;> omega
  · have hdiff : (p - q) % 2 ≠ 0 := by omega
    have hne : p ≠ q := by omega
    simp [hpq, hdiff, hne]

private theorem pairGammaShiftOrder_add (d e : ComplexCharacterData)
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : (d.exponent - e.exponent).re = 0) :
    pairGammaShiftOrder d e + pairGammaShiftOrder e d =
      if d.exponent = e.exponent ∧ d.weight.natAbs = e.weight.natAbs then -2 else 0 := by
  by_cases he : d.exponent = e.exponent
  · rw [pairGammaShiftOrder_four, pairGammaShiftOrder_four]
    calc
      _ = (crossingGammaShiftOrder (chB d) (chA e) + crossingGammaShiftOrder (chA e) (chB d)) +
          (crossingGammaShiftOrder (chA d) (chB e) + crossingGammaShiftOrder (chB e) (chA d)) +
          (crossingGammaShiftOrder (chA d) (chA e) + crossingGammaShiftOrder (chA e) (chA d)) +
          (crossingGammaShiftOrder (chB d) (chB e) + crossingGammaShiftOrder (chB e) (chB d)) :=
        by ring
      _ = _ := by
        simp only [crossingGammaShiftOrder_add, parity_bc, parity_ad, parity_ac, parity_bd,
          chA_exponent, chB_exponent, he, true_and]
        have hfour := fourGapOrder (d.weight.natAbs : ℤ) (e.weight.natAbs : ℤ)
          (by exact_mod_cast hp) (by exact_mod_cast hq)
        simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.natCast_inj] at hfour
        have houter : e.exponent - (d.weight.natAbs : ℂ) / 2 -
            (e.exponent + (e.weight.natAbs : ℂ) / 2) =
            -(((d.weight.natAbs : ℂ) + (e.weight.natAbs : ℂ)) / 2) := by ring
        have houter' : e.exponent + (d.weight.natAbs : ℂ) / 2 -
            (e.exponent - (e.weight.natAbs : ℂ) / 2) =
            ((d.weight.natAbs : ℂ) + (e.weight.natAbs : ℂ)) / 2 := by ring
        have hinner : e.exponent + (d.weight.natAbs : ℂ) / 2 -
            (e.exponent + (e.weight.natAbs : ℂ) / 2) =
            ((d.weight.natAbs : ℂ) - (e.weight.natAbs : ℂ)) / 2 := by ring
        have hinner' : e.exponent - (d.weight.natAbs : ℂ) / 2 -
            (e.exponent - (e.weight.natAbs : ℂ) / 2) =
            -(((d.weight.natAbs : ℂ) - (e.weight.natAbs : ℂ)) / 2) := by ring
        rw [houter, houter', hinner, hinner', realGammaSymmetricShiftOrder_neg,
          realGammaSymmetricShiftOrder_neg]
        simpa only [Int.natCast_mod, Int.natCast_add, Nat.cast_ofNat, Nat.cast_one] using hfour
  · have him : (d.exponent - e.exponent).im ≠ 0 := by
      intro hi
      exact he (sub_eq_zero.mp (Complex.ext (by simpa using hz) (by simpa using hi)))
    have him' : (e.exponent - d.exponent).im ≠ 0 := by
      rwa [← neg_sub, Complex.neg_im, neg_ne_zero]
    rw [pairGammaShiftOrder_of_im_ne d e him, pairGammaShiftOrder_of_im_ne e d him']
    simp [he]

private theorem pairReciprocalGamma_factor (d e : ComplexCharacterData) (k : ℂ) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ z, realInducedPairReciprocalGamma d e k z = z ^ pairGammaOrder d e k * Q z := by
  choose Q hQ hQ₀ hfactor using fun i : Fin 4 =>
    gammaReal_translate_factor (realInducedPairGammaArguments d e i + k)
  refine ⟨fun z => ∏ i : Fin 4, Q i z,
    Finset.univ.analyticAt_fun_prod (fun i _ => hQ i),
    Finset.prod_ne_zero_iff.mpr (fun i _ => hQ₀ i), fun z => ?_⟩
  simp_rw [realInducedPairReciprocalGamma, hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pairGammaOrder]
  rfl

private def pairCoarseOrder (d e : ComplexCharacterData) : ℕ :=
  if d.exponent = e.exponent ∧ d.weight.natAbs = e.weight.natAbs then 1 else 0

private theorem linear_factor (a : ℂ) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ P 0 ≠ 0 ∧
      ∀ z, z + a = z ^ (if a = 0 then 1 else 0 : ℕ) * P z := by
  by_cases ha : a = 0
  · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun z => by simp [ha]⟩
  · exact ⟨fun z => z + a, analyticAt_id.add analyticAt_const,
      by simpa, fun z => by simp [ha]⟩

private theorem pairCoarseGammaRatio_factor (d e : ComplexCharacterData)
    (hp : 0 < d.weight.natAbs) (hz : (d.exponent - e.exponent).re = 0) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ P 0 ≠ 0 ∧
      ∀ z, realInducedPairCoarseGammaRatio d e z = z ^ pairCoarseOrder d e * P z := by
  let c := d.exponent - e.exponent
  let a := c + ((d.weight - e.weight).natAbs : ℂ) / 2
  let b := c + ((d.weight + e.weight).natAbs : ℂ) / 2
  have hzero (n : ℕ) : c + (n : ℂ) / 2 = 0 ↔ d.exponent = e.exponent ∧ n = 0 := by
    constructor
    · intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, c, hz, Complex.div_ofNat_re, Complex.natCast_re,
        zero_add, Complex.zero_re] at hre
      have hn : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
      subst n
      exact ⟨sub_eq_zero.mp (by simpa [c] using h), rfl⟩
    · rintro ⟨he, rfl⟩
      simp [c, he]
  have ha : a = 0 ↔ d.exponent = e.exponent ∧ d.weight = e.weight := by
    dsimp only [a]
    rw [hzero]
    simp [sub_eq_zero]
  have hb : b = 0 ↔ d.exponent = e.exponent ∧ d.weight = -e.weight := by
    dsimp only [b]
    rw [hzero]
    simp [add_eq_zero_iff_eq_neg]
  have hord : (if a = 0 then 1 else 0 : ℕ) + (if b = 0 then 1 else 0) =
      pairCoarseOrder d e := by
    simp only [pairCoarseOrder, ha, hb, Int.natAbs_eq_natAbs_iff]
    by_cases he : d.exponent = e.exponent
    · have hne : d.weight ≠ 0 := by
        intro h
        simp [h] at hp
      by_cases hsub : d.weight = e.weight <;> by_cases hadd : d.weight = -e.weight <;>
        simp [he, hsub, hadd] <;> omega
    · simp [he]
  obtain ⟨A, hA, hA₀, hAf⟩ := linear_factor a
  obtain ⟨B, hB, hB₀, hBf⟩ := linear_factor b
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  refine ⟨fun z => (A z / (2 * (Real.pi : ℂ))) * (B z / (2 * (Real.pi : ℂ))),
    hA.div_const.mul hB.div_const,
    mul_ne_zero (div_ne_zero hA₀ hpi) (div_ne_zero hB₀ hpi), fun z => ?_⟩
  have h : realInducedPairCoarseGammaRatio d e z =
      ((z + a) / (2 * (Real.pi : ℂ))) * ((z + b) / (2 * (Real.pi : ℂ))) := by
    unfold realInducedPairCoarseGammaRatio
    change ((z + c + _) / _) * ((z + c + _) / _) = _
    simp only [a, b, add_assoc]
  rw [h, hAf, hBf, ← hord, pow_add]
  ring

private theorem pairScalarOrder_balance (d e : ComplexCharacterData)
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : (d.exponent - e.exponent).re = 0) :
    pairCoarseOrder d e + pairGammaOrder d e 1 +
      (pairCoarseOrder e d + pairGammaOrder e d 1) =
        pairGammaOrder d e 0 + pairGammaOrder e d 0 := by
  have h := pairGammaShiftOrder_add d e hp hq hz
  by_cases hde : d.exponent = e.exponent ∧ d.weight.natAbs = e.weight.natAbs
  · have hed := And.intro hde.1.symm hde.2.symm
    simp only [pairCoarseOrder, pairGammaShiftOrder, ite_eq_left hde, ite_eq_left hed] at h ⊢
    omega
  · have hed : ¬ (e.exponent = d.exponent ∧ e.weight.natAbs = d.weight.natAbs) :=
      fun h' => hde ⟨h'.1.symm, h'.2.symm⟩
    simp only [pairCoarseOrder, pairGammaShiftOrder, ite_eq_right hde, ite_eq_right hed] at h ⊢
    omega

/-- The Gamma scalar multiplying the generic four-character crossing map. -/
def realInducedPairGammaScalar (d e : ComplexCharacterData) (z : ℂ) : ℂ :=
  realInducedPairCoarseGammaRatio d e z * realInducedPairReciprocalGamma d e 1 z /
    realInducedPairReciprocalGamma d e 0 z

/-- At an imaginary relative central exponent, the product of the Gamma scalars
of opposite real induced-block swaps extends to an analytic unit at zero. -/
theorem realInducedPairGammaScalar_opposite_analytic (d e : ComplexCharacterData)
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : (d.exponent - e.exponent).re = 0) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧
      ∀ z ≠ 0, U z = realInducedPairGammaScalar d e z * realInducedPairGammaScalar e d (-z) := by
  have hz' : (e.exponent - d.exponent).re = 0 := by rw [← neg_sub, Complex.neg_re, hz, neg_zero]
  obtain ⟨A, hA, hA₀, hAf⟩ := pairCoarseGammaRatio_factor d e hp hz
  obtain ⟨B, hB, hB₀, hBf⟩ := pairCoarseGammaRatio_factor e d hq hz'
  obtain ⟨C, hC, hC₀, hCf⟩ := pairReciprocalGamma_factor d e 1
  obtain ⟨D, hD, hD₀, hDf⟩ := pairReciprocalGamma_factor e d 1
  obtain ⟨E, hE, hE₀, hEf⟩ := pairReciprocalGamma_factor d e 0
  obtain ⟨F, hF, hF₀, hFf⟩ := pairReciprocalGamma_factor e d 0
  let P (z : ℂ) := A z * C z * (B (-z) * D (-z)) * (-1) ^ (pairCoarseOrder e d + pairGammaOrder e d 1)
  let Q (z : ℂ) := E z * F (-z) * (-1) ^ pairGammaOrder e d 0
  have haneg {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) : AnalyticAt ℂ (fun z => G (-z)) 0 :=
    (show AnalyticAt ℂ G (-0) from by simpa using hG).comp analyticAt_id.neg
  have hP : AnalyticAt ℂ P 0 :=
    ((hA.mul hC).mul ((haneg hB).mul (haneg hD))).mul analyticAt_const
  have hQ : AnalyticAt ℂ Q 0 := (hE.mul (haneg hF)).mul analyticAt_const
  have hP₀ : P 0 ≠ 0 := by simp [P, hA₀, hB₀, hC₀, hD₀]
  have hQ₀ : Q 0 ≠ 0 := by simp [Q, hE₀, hF₀]
  refine ⟨fun z => P z / Q z, hP.div hQ hQ₀, div_ne_zero hP₀ hQ₀, fun z hz₀ => ?_⟩
  have hnegPow (n : ℕ) : (-z) ^ n = z ^ n * (-1) ^ n := by rw [← mul_pow, mul_neg_one]
  have hnum :
      realInducedPairCoarseGammaRatio d e z * realInducedPairReciprocalGamma d e 1 z *
        (realInducedPairCoarseGammaRatio e d (-z) * realInducedPairReciprocalGamma e d 1 (-z)) =
      z ^ (pairCoarseOrder d e + pairGammaOrder d e 1 +
        (pairCoarseOrder e d + pairGammaOrder e d 1)) * P z := by
    simp only [hAf, hBf, hCf, hDf, P, pow_add, hnegPow]
    ring
  have hden : realInducedPairReciprocalGamma d e 0 z * realInducedPairReciprocalGamma e d 0 (-z) =
      z ^ (pairGammaOrder d e 0 + pairGammaOrder e d 0) * Q z := by
    simp only [hEf, hFf, Q, pow_add, hnegPow]
    ring
  rw [realInducedPairGammaScalar, realInducedPairGammaScalar, div_mul_div_comm, hnum, hden,
    pairScalarOrder_balance d e hp hq hz, mul_div_mul_left _ _ (pow_ne_zero _ hz₀)]

end Langlands.NormalizedIntertwining.Archimedean
