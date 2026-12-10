import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairEntireNumerator
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairFineIntegral

/-! Comparison of the entire normalized coefficients with the convergent size-two integral. -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open MeasureTheory
open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open RealCharacterInducedSwap RealCharacterPair RealInducedSwapIntegralNormalization
open RealExponentDeformation (blockFrobMap_eqOn evalAt evalAt_apply)
open RealBlockMultiplier RealBlockFrobeniusMap RealBlockMultiplierAnalytic
open RealInducedSwapGeneric RealInducedSwapInverse RealInducedPairGammaMap

theorem blockFrobMap_eqOn_of_multiplier_eq {n p : ℕ} {ds es ds' es' : List RealBlock}
    {ε ε' : ℤ} {s s' : ℂ} {m m' : ℤ → ℂ}
    (D : IsBlockFrobData n ds es p ε s m) (D' : IsBlockFrobData n ds' es' p ε' s' m')
    (hm : m' = m) {f : KF n ds} {f' : KF n ds'}
    (hf : Set.EqOn f'.val f.val (unitaryCompact ℝ n)) :
    Set.EqOn (blockFrobMap D' f').val (blockFrobMap D f).val (unitaryCompact ℝ n) := by
  subst m'
  exact blockFrobMap_eqOn D D' hf

variable {d e d' e' : ComplexCharacterData} {z : ℂ}

private theorem pair_parameters_eq (hd : d'.weight = d.weight) (he : e'.weight = e.weight)
    (hgap : d'.exponent - e'.exponent = d.exponent - e.exponent + z) :
    (chB d').exponent - (chA e').exponent = (chB d).exponent - (chA e).exponent + z ∧
    (chA d').exponent - (chA e').exponent = (chA d).exponent - (chA e).exponent + z ∧
    (chB d').exponent - (chB e').exponent = (chB d).exponent - (chB e).exponent + z ∧
    (chA d').exponent - (chB e').exponent = (chA d).exponent - (chB e).exponent + z := by
  simp only [chA_exponent, chB_exponent, hd, he]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linear_combination hgap

/-- Under `IsGenericShift d e z`, matching the weights and shifting the relative exponent
by `z` identifies the ordinary primed composite with the shifted base composite on `O(4)`
for inputs that agree there. -/
theorem real_inducedPair_genericRawMap_eqOn (hd : d'.weight = d.weight) (he : e'.weight = e.weight)
    (hgap : d'.exponent - e'.exponent = d.exponent - e.exponent + z) (hg : IsGenericShift d e z)
    {f : KF 4 (source d e)} {f' : KF 4 (source d' e')}
    (hf : Set.EqOn f'.val f.val (unitaryCompact ℝ 4)) :
    Set.EqOn (rawMap d' e' f').val
      (RealInducedSwapShifted.rawMap d e (genericFourCrossings hg) f).val (unitaryCompact ℝ 4) := by
  obtain ⟨hbc, hac, hbd, had⟩ := pair_parameters_eq hd he hgap
  have h₀ : Set.EqOn
      (Submodule.inclusion (source_le_expanded d' e') f').val
      (Submodule.inclusion (source_le_expanded d e) f).val (unitaryCompact ℝ 4) := hf
  have h₁ := blockFrobMap_eqOn_of_multiplier_eq
    (RealInducedSwapShifted.dataBC d e (genericFourCrossings hg)) (dataBC d' e')
    (by simp [multiplier, genericFourCrossings, genericCrossing, hbc, parity_bc, he]) h₀
  have h₂ := blockFrobMap_eqOn_of_multiplier_eq
    (RealInducedSwapShifted.dataAC d e (genericFourCrossings hg)) (dataAC d' e')
    (by simp [multiplier, genericFourCrossings, genericCrossing, hac, parity_ac, hd, he]) h₁
  have h₃ := blockFrobMap_eqOn_of_multiplier_eq
    (RealInducedSwapShifted.dataBD d e (genericFourCrossings hg)) (dataBD d' e')
    (by simp [multiplier, genericFourCrossings, genericCrossing, hbd, parity_bd]) h₂
  exact blockFrobMap_eqOn_of_multiplier_eq
    (RealInducedSwapShifted.dataAD d e (genericFourCrossings hg)) (dataAD d' e')
    (by simp [multiplier, genericFourCrossings, genericCrossing, had, parity_ad, hd]) h₃

private theorem pair_reciprocalGamma_eq (hd : d'.weight = d.weight) (he : e'.weight = e.weight)
    (hgap : d'.exponent - e'.exponent = d.exponent - e.exponent + z) (k : ℂ) :
    realInducedPairReciprocalGamma d' e' k 0 = realInducedPairReciprocalGamma d e k z := by
  obtain ⟨hbc, hac, hbd, had⟩ := pair_parameters_eq hd he hgap
  have harg (a b : ℂ) : a + z + b + k = a + b + k + z := by ring
  have harg₀ (a : ℂ) : a + z + k = a + k + z := by ring
  simp [realInducedPairReciprocalGamma, Fin.prod_univ_four, realInducedPairGammaArguments,
    realCharacterGammaArgument, hbc, hac, hbd, had,
    parity_bc, parity_ac, parity_bd, parity_ad, hd, he, harg, harg₀]

/-- The Haar scaling and parity phase of the lowest-mode scalar of a real crossing. -/
def realCharacterSwapPhase (μ : AdditiveHaarMeasure ℝ) (ε : ℤ) : ℂ :=
  (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ) * Complex.I ^ ε.natAbs

/-- The product of the Haar and parity factors of the four singleton scalars. -/
def realInducedPairHaarPhase (μ : AdditiveHaarMeasure ℝ) (d e : ComplexCharacterData) : ℂ :=
  realCharacterSwapPhase μ (pairParity (chA e) (chB d)) * realCharacterSwapPhase μ (pairParity (chA e) (chA d)) *
    realCharacterSwapPhase μ (pairParity (chB e) (chB d)) * realCharacterSwapPhase μ (pairParity (chB e) (chA d))

/-- The lowest-mode scalar written as a ratio of entire reciprocal Gamma factors. -/
theorem realCharacterSwapScalar_eq_ratio (μ : AdditiveHaarMeasure ℝ) (x y : RealCharacterData) :
    realCharacterSwapScalar μ (pairParity y x).natAbs (x.exponent - y.exponent) =
      realCharacterSwapPhase μ (pairParity y x) *
        (gammaReal.denominator (realCharacterGammaArgument x y + 1) /
          gammaReal.denominator (realCharacterGammaArgument x y)) := by
  unfold realCharacterSwapScalar realCharacterSwapPhase realCharacterGammaArgument
  rcases pairParity_eq y x with h | h <;>
    rw [h] <;> simp [gammaReal, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

private theorem pair_characterScalar_eq_ratio (μ : AdditiveHaarMeasure ℝ) (d e : ComplexCharacterData) :
    realInducedPairCharacterScalar μ d e = realInducedPairHaarPhase μ d e *
      (realInducedPairReciprocalGamma d e 1 0 / realInducedPairReciprocalGamma d e 0 0) := by
  simp [realInducedPairCharacterScalar, realCharacterSwapScalar_eq_ratio, realInducedPairHaarPhase,
    realInducedPairReciprocalGamma, Fin.prod_univ_four, realInducedPairGammaArguments,
    div_eq_mul_inv]
  ring

private theorem pair_reciprocalGamma_ne_zero (h : 0 < ((chB d).exponent - (chA e).exponent).re) :
    realInducedPairReciprocalGamma d e 0 0 ≠ 0 := by
  unfold realInducedPairReciprocalGamma
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [add_zero]
  apply inv_ne_zero
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  have h₀ : 0 ≤ (d.weight.natAbs : ℝ) := Nat.cast_nonneg _
  have h₁ : 0 ≤ (e.weight.natAbs : ℝ) := Nat.cast_nonneg _
  have h₂ : 0 ≤ (((e.weight.natAbs + 1) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h₃ : 0 ≤ (((d.weight.natAbs + e.weight.natAbs) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h₄ : 0 ≤ (((d.weight.natAbs + 1) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [chA_exponent, chB_exponent, Complex.sub_re, Complex.add_re,
    Complex.div_ofNat_re, Complex.natCast_re] at h
  fin_cases i
  · change 0 < (realCharacterGammaArgument (chB d) (chA e)).re
    simp only [realCharacterGammaArgument, chA_exponent, chB_exponent, parity_bc,
      Int.cast_natCast, Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
    linarith
  · change 0 < (realCharacterGammaArgument (chA d) (chA e)).re
    simp only [realCharacterGammaArgument, chA_exponent, parity_ac,
      Int.cast_natCast, Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
    linarith
  · change 0 < (realCharacterGammaArgument (chB d) (chB e)).re
    simp only [realCharacterGammaArgument, chB_exponent, parity_bd, Int.cast_zero, add_zero,
      Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
    linarith
  · change 0 < (realCharacterGammaArgument (chA d) (chB e)).re
    simp only [realCharacterGammaArgument, chA_exponent, chB_exponent, parity_ad,
      Int.cast_natCast, Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
    linarith

/-- For nonzero base weights and a base relative exponent in the closed right half-plane,
take matching weights, a nonzero generic shift of the relative exponent, and a primed
first crossing gap with positive real part. On compact-finite inputs agreeing on `O(4)`,
the reduced numerator times the Haar phase equals the compact coefficient of the
primed integral times the coarse Gamma ratio and the reduced denominator. -/
theorem real_inducedPair_reducedCoefficient_eq_integral (μ : AdditiveHaarMeasure ℝ)
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hcenter : 0 ≤ (d.exponent - e.exponent).re)
    (hd : d'.weight = d.weight) (he : e'.weight = e.weight)
    (hgap : d'.exponent - e'.exponent = d.exponent - e.exponent + z)
    (hconv : 0 < ((chB d').exponent - (chA e').exponent).re)
    (hg : IsGenericShift d e z) (hz : z ≠ 0)
    {f : KF 4 (source d e)} {f' : KF 4 (source d' e')}
    (hf : Set.EqOn f'.val f.val (unitaryCompact ℝ 4))
    (g : Langlands.GeneralLinear 4 ℝ) (hk : g ∈ unitaryCompact ℝ 4) :
    realInducedPairReducedDenominator d e z * realInducedPairCoarseGammaRatio d e z *
      (∫ x : InversionCoordinates realInducedPairShape realInducedPairSwap → ℝ,
        f'.val (inversionIntegralArgument (B := realInducedPairShape) realInducedPairSwap x g)
        ∂(Measure.pi fun _ => μ.measure)) =
    realInducedPairHaarPhase μ d e * realInducedPairReducedNumerator d e f g z := by
  have hphase : realInducedPairHaarPhase μ d' e' = realInducedPairHaarPhase μ d e := by
    simp [realInducedPairHaarPhase, parity_bc, parity_ac, parity_bd, parity_ad, hd, he]
  have hD₀ : realInducedPairReciprocalGamma d e 0 z ≠ 0 := by
    rw [← pair_reciprocalGamma_eq hd he hgap]
    exact pair_reciprocalGamma_ne_zero hconv
  obtain ⟨_, hD⟩ := realInducedPairReducedDenominator_spec hp hq hcenter
  have hN := realInducedPairReducedNumerator_spec hp hq hcenter f g z
  have hR := real_inducedPair_genericRawMap_eqOn hd he hgap hg hf hk
  rw [real_inducedPair_integral_eq_rawMap μ d' e' hconv,
    pair_characterScalar_eq_ratio, hphase, pair_reciprocalGamma_eq hd he hgap,
    pair_reciprocalGamma_eq hd he hgap, hR]
  apply mul_left_cancel₀ (pow_ne_zero (realInducedPairCharacterPoleOrder d e) hz)
  have hmul : z ^ realInducedPairCharacterPoleOrder d e *
      (realInducedPairReducedDenominator d e z * realInducedPairCoarseGammaRatio d e z) =
      realInducedPairReciprocalGamma d e 0 z * realInducedPairCoarseGammaRatio d e z := by
    rw [hD z, mul_assoc]
  conv_lhs => rw [← mul_assoc, hmul]
  conv_rhs => rw [mul_left_comm, ← hN]
  rw [entireMap_eq_generic d e hg]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, evalAt_apply]
  field_simp [hD₀]

end Langlands.NormalizedIntertwining.Archimedean
