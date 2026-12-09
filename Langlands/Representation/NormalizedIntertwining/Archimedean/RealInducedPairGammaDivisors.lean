import Langlands.LocalFactor.Archimedean.GammaSimplePoles
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairScalarPoles

/-! The two real Gamma products in the four-character expansion of a real block swap. -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair RealInducedSwapIntegralNormalization
open RealInducedSwapRegularizedFamily RealInducedSwapRegularization
open scoped Classical

/-- The Gamma argument at the center for the crossing of `x` over `y`. -/
def realCharacterGammaArgument (x y : RealCharacterData) : ℂ :=
  x.exponent - y.exponent + (pairParity y x : ℂ)

/-- The four Gamma arguments, in the order of the four adjacent swaps. -/
def realInducedPairGammaArguments (d e : ComplexCharacterData) : Fin 4 → ℂ :=
  ![realCharacterGammaArgument (chB d) (chA e), realCharacterGammaArgument (chA d) (chA e),
    realCharacterGammaArgument (chB d) (chB e), realCharacterGammaArgument (chA d) (chB e)]

/-- The product of reciprocal real Gamma factors, with a common shift `k` in the arguments. -/
def realInducedPairReciprocalGamma (d e : ComplexCharacterData) (k z : ℂ) : ℂ :=
  ∏ i : Fin 4, gammaReal.denominator (realInducedPairGammaArguments d e i + k + z)

/-- A shifted reciprocal real Gamma factor has a simple linear divisor exactly at its
pole centers. -/
theorem gammaReal_translate_factor (a : ℂ) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ z, gammaReal.denominator (a + z) =
        z ^ (if gammaReal.IsPole a then 1 else 0 : ℕ) * Q z := by
  by_cases ha : gammaReal.IsPole a
  · obtain ⟨q, hq, hq₀, hfactor⟩ := gammaReal_hasSimplePoles.factor ha
    refine ⟨fun z => q (a + z), (hq.analyticAt (a + 0)).comp (analyticAt_const.add analyticAt_id),
      by simpa, fun z => ?_⟩
    rw [hfactor, ite_eq_left ha, pow_one, add_sub_cancel_left]
  · refine ⟨fun z => gammaReal.denominator (a + z),
      (gammaReal.entire.analyticAt (a + 0)).comp (analyticAt_const.add analyticAt_id),
      by simpa [ReciprocalEntire.IsPole] using ha, fun z => by simp [ha]⟩

private theorem shiftedGamma_pole_iff {ν : ℂ} {ε : ℤ} :
    gammaReal.IsPole (ν + (ε : ℂ) + 1) ↔ ∃ r : ℕ, ν = -((ε : ℂ) + 2 * r + 1) := by
  rw [gammaReal_isPole]
  constructor <;> rintro ⟨r, hr⟩ <;> exact ⟨r, by linear_combination hr⟩

private theorem realCharacterGamma_shift_factor {ν : ℂ} {ε : ℤ} {c : Option ℕ}
    (hc : ValidChoice ν ε c) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ z, gammaReal.denominator (ν + (ε : ℂ) + 1 + z) = z ^ order c * Q z := by
  obtain ⟨Q, hQ, hQ₀, hfactor⟩ := gammaReal_translate_factor (ν + (ε : ℂ) + 1)
  refine ⟨Q, hQ, hQ₀, fun z => ?_⟩
  cases c with
  | none =>
      have hn : ¬ gammaReal.IsPole (ν + (ε : ℂ) + 1) := by
        rw [shiftedGamma_pole_iff]
        exact fun ⟨r, hr⟩ => hc r hr
      simpa [order, hn] using hfactor z
  | some r =>
      have hp : gammaReal.IsPole (ν + (ε : ℂ) + 1) := shiftedGamma_pole_iff.mpr ⟨r, hc⟩
      simpa [order, hp] using hfactor z

/-- The shifted Gamma product vanishes to exactly the order of the removed generic
multiplier denominators. -/
theorem realInducedPair_shiftedGamma_factor {d e : ComplexCharacterData} {c : Choices}
    (hc : Valid d e c) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ z, realInducedPairReciprocalGamma d e 1 z = z ^ totalOrder c * Q z := by
  obtain ⟨qbc, hbc, hbc₀, hbc'⟩ := realCharacterGamma_shift_factor hc.1
  obtain ⟨qac, hac, hac₀, hac'⟩ := realCharacterGamma_shift_factor hc.2.1
  obtain ⟨qbd, hbd, hbd₀, hbd'⟩ := realCharacterGamma_shift_factor hc.2.2.1
  obtain ⟨qad, had, had₀, had'⟩ := realCharacterGamma_shift_factor hc.2.2.2
  refine ⟨fun z => qbc z * (qac z * (qbd z * qad z)), hbc.mul (hac.mul (hbd.mul had)),
    mul_ne_zero hbc₀ (mul_ne_zero hac₀ (mul_ne_zero hbd₀ had₀)), fun z => ?_⟩
  simp [realInducedPairReciprocalGamma, Fin.prod_univ_four, realInducedPairGammaArguments,
    realCharacterGammaArgument, hbc', hac', hbd', had', totalOrder, pow_add]
  ring

private theorem gammaReal_pole_int (t ε : ℤ) :
    gammaReal.IsPole ((t : ℂ) + (ε : ℂ)) ↔ ∃ r : ℕ, t + ε = -(2 * (r : ℤ)) := by
  rw [gammaReal_isPole]
  constructor <;> rintro ⟨r, hr⟩ <;> exact ⟨r, by exact_mod_cast hr⟩

private theorem pair_ad_not_pole {d e : ComplexCharacterData}
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re) :
    ¬ RealCharacterFactorPole (chA d) (chB e) := by
  change (gammaReal.denominator _ ≠ 0)
  apply inv_ne_zero
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp only [chA_exponent, chB_exponent, Complex.sub_re, Complex.add_re,
    Complex.div_ofNat_re, Complex.natCast_re, parity_ad, Int.cast_natCast]
  have hp' : (0 : ℝ) < d.weight.natAbs := by exact_mod_cast hp
  have hq' : (0 : ℝ) < e.weight.natAbs := by exact_mod_cast hq
  rw [Complex.sub_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) ((d.weight.natAbs + 1) % 2)]

private theorem pair_bc_excludes_middle {d e : ComplexCharacterData}
    (hbc : RealCharacterFactorPole (chB d) (chA e)) :
    ¬ RealCharacterFactorPole (chA d) (chA e) ∧
      ¬ RealCharacterFactorPole (chB d) (chB e) := by
  obtain ⟨r, hr⟩ := (gammaReal_isPole _).mp hbc
  let m := (e.weight.natAbs + 1) % 2 + 2 * r
  have hm : (chB d).exponent - (chA e).exponent = -(m : ℂ) := by
    change (chB d).exponent - (chA e).exponent + (pairParity (chA e) (chB d) : ℂ) = _ at hr
    rw [parity_bc, Int.cast_natCast] at hr
    unfold m
    push_cast
    linear_combination hr
  obtain ⟨hac, hbd, _⟩ := exponent_differences hm
  constructor
  · intro h
    unfold RealCharacterFactorPole at h
    rw [hac, parity_ac, gammaReal_pole_int] at h
    obtain ⟨s, hs⟩ := h
    dsimp [m] at hs
    omega
  · intro h
    unfold RealCharacterFactorPole at h
    rw [hbd, parity_bd, gammaReal_pole_int] at h
    obtain ⟨s, hs⟩ := h
    dsimp [m] at hs
    omega

private theorem pair_middle_poles {d e : ComplexCharacterData}
    (hz : 0 ≤ (d.exponent - e.exponent).re)
    (hac : RealCharacterFactorPole (chA d) (chA e))
    (hbd : RealCharacterFactorPole (chB d) (chB e)) :
    d.weight.natAbs = e.weight.natAbs ∧ d.exponent = e.exponent := by
  unfold RealCharacterFactorPole at hac hbd
  rw [parity_ac, Int.cast_natCast] at hac
  rw [parity_bd, Int.cast_zero, add_zero] at hbd
  obtain ⟨r, hr⟩ := (gammaReal_isPole _).mp hac
  obtain ⟨s, hs⟩ := (gammaReal_isPole _).mp hbd
  simp only [chA_exponent, chB_exponent] at hr hs
  have hdiff : d.exponent - e.exponent =
      -((2 * (r : ℂ) + 2 * (s : ℂ) + ((d.weight.natAbs + e.weight.natAbs) % 2 : ℕ)) / 2) := by
    linear_combination (hr + hs) / 2
  have hsum : (2 * (r : ℝ) + 2 * (s : ℝ) + ((d.weight.natAbs + e.weight.natAbs) % 2 : ℕ)) ≤ 0 := by
    rw [hdiff] at hz
    have hre (n : ℕ) : ((2 : ℂ) * (n : ℂ)).re = 2 * (n : ℝ) := by simp
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re, hre] at hz
    linarith
  have hr₀ : (r : ℂ) = 0 := by
    have h : (r : ℝ) = 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s,
        Nat.cast_nonneg (α := ℝ) ((d.weight.natAbs + e.weight.natAbs) % 2)]
    exact_mod_cast h
  have hs₀ : (s : ℂ) = 0 := by
    have h : (s : ℝ) = 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s,
        Nat.cast_nonneg (α := ℝ) ((d.weight.natAbs + e.weight.natAbs) % 2)]
    exact_mod_cast h
  have hε₀ : ((((d.weight.natAbs + e.weight.natAbs) % 2 : ℕ)) : ℂ) = 0 := by
    have h : ((((d.weight.natAbs + e.weight.natAbs) % 2 : ℕ)) : ℝ) = 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s,
        Nat.cast_nonneg (α := ℝ) ((d.weight.natAbs + e.weight.natAbs) % 2)]
    exact_mod_cast h
  have hexp : d.exponent = e.exponent := by
    apply sub_eq_zero.mp
    simpa [hr₀, hs₀, hε₀] using hdiff
  refine ⟨?_, hexp⟩
  rw [hexp, hs₀] at hs
  have hw : (d.weight.natAbs : ℂ) = (e.weight.natAbs : ℂ) := by linear_combination -2 * hs
  exact_mod_cast hw

/-- For positive absolute induction weights and `0 ≤ (d.exponent - e.exponent).re`,
this is the vanishing order at zero of the unshifted reciprocal Gamma product,
as shown by `realInducedPair_unshiftedGamma_factor`. -/
def realInducedPairCharacterPoleOrder (d e : ComplexCharacterData) : ℕ :=
  if RealInducedPairCharacterPole d e then
    if RealCharacterFactorPole (chA d) (chA e) ∧ RealCharacterFactorPole (chB d) (chB e)
    then 2 else 1
  else 0

/-- A double character pole in the closed half-plane requires equal weights in absolute
value and zero relative exponent. -/
theorem realInducedPair_double_characterPole {d e : ComplexCharacterData}
    (hz : 0 ≤ (d.exponent - e.exponent).re) (h : realInducedPairCharacterPoleOrder d e = 2) :
    d.weight.natAbs = e.weight.natAbs ∧ d.exponent = e.exponent := by
  unfold realInducedPairCharacterPoleOrder at h
  split_ifs at h with _ hm
  · exact pair_middle_poles hz hm.1 hm.2
  all_goals omega

/-- The unshifted Gamma product, divided by its linear factors at the center, is
analytic with nonzero value there. -/
theorem realInducedPair_unshiftedGamma_factor {d e : ComplexCharacterData}
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ z, realInducedPairReciprocalGamma d e 0 z = z ^ realInducedPairCharacterPoleOrder d e * Q z := by
  obtain ⟨qbc, hbc, hbc₀, hbc'⟩ := gammaReal_translate_factor (realCharacterGammaArgument (chB d) (chA e))
  obtain ⟨qac, hac, hac₀, hac'⟩ := gammaReal_translate_factor (realCharacterGammaArgument (chA d) (chA e))
  obtain ⟨qbd, hbd, hbd₀, hbd'⟩ := gammaReal_translate_factor (realCharacterGammaArgument (chB d) (chB e))
  obtain ⟨qad, had, had₀, had'⟩ := gammaReal_translate_factor (realCharacterGammaArgument (chA d) (chB e))
  change ∀ z, _ = z ^ (if RealCharacterFactorPole (chB d) (chA e) then 1 else 0 : ℕ) * _ at hbc'
  change ∀ z, _ = z ^ (if RealCharacterFactorPole (chA d) (chA e) then 1 else 0 : ℕ) * _ at hac'
  change ∀ z, _ = z ^ (if RealCharacterFactorPole (chB d) (chB e) then 1 else 0 : ℕ) * _ at hbd'
  change ∀ z, _ = z ^ (if RealCharacterFactorPole (chA d) (chB e) then 1 else 0 : ℕ) * _ at had'
  have hAD := pair_ad_not_pole hp hq hz
  have horder : (if RealCharacterFactorPole (chB d) (chA e) then 1 else 0 : ℕ) +
      (if RealCharacterFactorPole (chA d) (chA e) then 1 else 0) +
      (if RealCharacterFactorPole (chB d) (chB e) then 1 else 0) +
      (if RealCharacterFactorPole (chA d) (chB e) then 1 else 0) = realInducedPairCharacterPoleOrder d e := by
    rw [realInducedPairCharacterPoleOrder]
    by_cases hBC : RealCharacterFactorPole (chB d) (chA e)
    · obtain ⟨hAC, hBD⟩ := pair_bc_excludes_middle hBC
      simp [RealInducedPairCharacterPole, hBC, hAC, hBD, hAD]
    · by_cases hAC : RealCharacterFactorPole (chA d) (chA e) <;>
        by_cases hBD : RealCharacterFactorPole (chB d) (chB e) <;>
        simp [RealInducedPairCharacterPole, hBC, hAC, hBD, hAD]
  refine ⟨fun z => qbc z * (qac z * (qbd z * qad z)), hbc.mul (hac.mul (hbd.mul had)),
    mul_ne_zero hbc₀ (mul_ne_zero hac₀ (mul_ne_zero hbd₀ had₀)), fun z => ?_⟩
  rw [← horder]
  simp [realInducedPairReciprocalGamma, Fin.prod_univ_four, realInducedPairGammaArguments,
    hbc', hac', hbd', had', pow_add]
  ac_rfl

end Langlands.NormalizedIntertwining.Archimedean
