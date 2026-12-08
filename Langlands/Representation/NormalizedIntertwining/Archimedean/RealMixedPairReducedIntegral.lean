import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairIntegral

/-! Comparison of the centered mixed-size numerator with the convergent integral. -/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean
namespace RealMixedPair

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open RealCharacterInducedSwap RealCharacterPair RealBlockFrobeniusMap RealBlockMultiplierAnalytic
open RealInducedSwapGeneric (pairParity_comm)
open RealExponentDeformation (evalAt_apply)
open RealMixedPairGammaMap

set_option backward.isDefEq.respectTransparency false

variable {c c' : RealCharacterData} {d d' : ComplexCharacterData} {b : Bool} {z : ℂ}

private theorem pairParity_A_eq (hc : c'.parity = c.parity) (hd : d'.weight = d.weight) :
    pairParity c' (chA d') = pairParity c (chA d) := by
  rw [pairParity_c_chA, pairParity_c_chA, hc, hd]

private theorem pairParity_B_eq (hc : c'.parity = c.parity) : pairParity c' (chB d') = pairParity c (chB d) := by
  rw [pairParity_comm c' (chB d'), pairParity_comm c (chB d), pairParity_chB_c, pairParity_chB_c, hc]

/-- The shifts that preserve the parities, weight and shifted relative exponent preserve
the compact values of the entire mixed-size operator. -/
theorem entireMap_eqOn_of_shift (hc : c'.parity = c.parity) (hd : d'.weight = d.weight)
    (hgap : relativeExponent b c' d' = relativeExponent b c d + z)
    {f : KF 3 (source b c d)} {f' : KF 3 (source b c' d')}
    (hf : Set.EqOn f'.val f.val (unitaryCompact ℝ 3)) :
    Set.EqOn (entireMap b c' d' 0 f').val (entireMap b c d z f).val (unitaryCompact ℝ 3) := by
  have hA := pairParity_A_eq hc hd
  have hB := pairParity_B_eq (d := d) (d' := d') hc
  cases b
  · change c'.exponent - d'.exponent = c.exponent - d.exponent + z at hgap
    have ha : c'.exponent - (chA d').exponent + 0 = c.exponent - (chA d).exponent + z := by
      simp only [chA_exponent, hd]
      linear_combination hgap
    have hb : c'.exponent - (chB d').exponent + 0 = c.exponent - (chB d).exponent + z := by
      simp only [chB_exponent, hd]
      linear_combination hgap
    have H := blockFrobMap_eqOn_of_multiplier_eq (characterFirst_dataA c d z)
      (characterFirst_dataA c' d' 0) (by
        change realGammaRegularizedMultiplier _ (pairParity (chA d') c') =
          realGammaRegularizedMultiplier _ (pairParity (chA d) c)
        rw [ha, pairParity_comm (chA d') c', pairParity_comm (chA d) c, hA]) hf
    exact blockFrobMap_eqOn_of_multiplier_eq (characterFirst_dataB c d z) (characterFirst_dataB c' d' 0)
      (by change realGammaRegularizedMultiplier _ (pairParity (chB d') c') =
          realGammaRegularizedMultiplier _ (pairParity (chB d) c)
          rw [hb, pairParity_comm (chB d') c', pairParity_comm (chB d) c, hB]) H
  · change d'.exponent - c'.exponent = d.exponent - c.exponent + z at hgap
    have ha : (chA d').exponent - c'.exponent + 0 = (chA d).exponent - c.exponent + z := by
      simp only [chA_exponent, hd]
      linear_combination hgap
    have hb : (chB d').exponent - c'.exponent + 0 = (chB d).exponent - c.exponent + z := by
      simp only [chB_exponent, hd]
      linear_combination hgap
    have H := blockFrobMap_eqOn_of_multiplier_eq (inducedFirst_dataB c d z)
      (inducedFirst_dataB c' d' 0) (by
        change realGammaRegularizedMultiplier _ (pairParity c' (chB d')) =
          realGammaRegularizedMultiplier _ (pairParity c (chB d))
        rw [hb, hB]) hf
    exact blockFrobMap_eqOn_of_multiplier_eq (inducedFirst_dataA c d z) (inducedFirst_dataA c' d' 0)
      (by change realGammaRegularizedMultiplier _ (pairParity c' (chA d')) =
          realGammaRegularizedMultiplier _ (pairParity c (chA d))
          rw [ha, hA]) H

private theorem reciprocalGamma_shift (hc : c'.parity = c.parity) (hd : d'.weight = d.weight)
    (hgap : relativeExponent b c' d' = relativeExponent b c d + z) :
    reciprocalGamma b c' d' 0 = reciprocalGamma b c d z := by
  have hA := pairParity_A_eq hc hd
  have hB := pairParity_B_eq (d := d) (d' := d') hc
  have harg (u v : ℂ) : u + z + v = u + v + z := by ring
  cases b
  · change c'.exponent - d'.exponent = c.exponent - d.exponent + z at hgap
    have ha : c'.exponent - (chA d').exponent = c.exponent - (chA d).exponent + z := by
      simp only [chA_exponent, hd]
      linear_combination hgap
    have hb : c'.exponent - (chB d').exponent = c.exponent - (chB d).exponent + z := by
      simp only [chB_exponent, hd]
      linear_combination hgap
    simp [reciprocalGamma, firstArgument, secondArgument, realCharacterGammaArgument, ha, hb,
      pairParity_comm (chA d') c', pairParity_comm (chA d) c,
      pairParity_comm (chB d') c', pairParity_comm (chB d) c, hA, hB, harg]
  · change d'.exponent - c'.exponent = d.exponent - c.exponent + z at hgap
    have ha : (chA d').exponent - c'.exponent = (chA d).exponent - c.exponent + z := by
      simp only [chA_exponent, hd]
      linear_combination hgap
    have hb : (chB d').exponent - c'.exponent = (chB d).exponent - c.exponent + z := by
      simp only [chB_exponent, hd]
      linear_combination hgap
    simp [reciprocalGamma, firstArgument, secondArgument, realCharacterGammaArgument, ha, hb, hA, hB, harg]

private theorem reciprocalGamma_ne_zero (hpos : 0 < (relativeExponent b c d - (d.weight.natAbs : ℂ) / 2).re) :
    reciprocalGamma b c d 0 ≠ 0 := by
  have hΓ (x y : RealCharacterData) (hxy : 0 < (x.exponent - y.exponent).re) :
      gammaReal.denominator (realCharacterGammaArgument x y) ≠ 0 := by
    apply inv_ne_zero
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    rcases pairParity_eq y x with h | h <;>
      simp only [realCharacterGammaArgument, h, Int.cast_zero, Int.cast_one, Complex.add_re,
        Complex.zero_re, Complex.one_re] <;> linarith
  simp only [reciprocalGamma, add_zero]
  apply mul_ne_zero
  · cases b
    · apply hΓ c (chA d)
      change 0 < (c.exponent - d.exponent - (d.weight.natAbs : ℂ) / 2).re at hpos
      simpa only [chA_exponent, sub_add_eq_sub_sub] using hpos
    · apply hΓ (chB d) c
      change 0 < (d.exponent - c.exponent - (d.weight.natAbs : ℂ) / 2).re at hpos
      simpa only [chB_exponent, sub_right_comm] using hpos
  · cases b
    · apply hΓ c (chB d)
      change 0 < (c.exponent - d.exponent - (d.weight.natAbs : ℂ) / 2).re at hpos
      simp only [chB_exponent, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re] at hpos ⊢
      linarith [Nat.cast_nonneg (α := ℝ) d.weight.natAbs]
    · apply hΓ (chA d) c
      change 0 < (d.exponent - c.exponent - (d.weight.natAbs : ℂ) / 2).re at hpos
      simp only [chA_exponent, Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re] at hpos ⊢
      linarith [Nat.cast_nonneg (α := ℝ) d.weight.natAbs]

/-- The reduced scalar coefficient recovers the convergent compact integral multiplied by
the coarse Gamma ratio and the regularized denominator. -/
theorem reducedCoefficient_eq_integral (μ : AdditiveHaarMeasure ℝ)
    (hw : 0 < d.weight.natAbs) (hcenter : 0 ≤ (relativeExponent b c d).re)
    (hc : c'.parity = c.parity) (hd : d'.weight = d.weight)
    (hgap : relativeExponent b c' d' = relativeExponent b c d + z) (hz : z ≠ 0)
    (hpos : 0 < (relativeExponent b c' d' - (d'.weight.natAbs : ℂ) / 2).re)
    (him : (relativeExponent b c' d').im ≠ 0)
    {f : KF 3 (source b c d)} {f' : KF 3 (source b c' d')}
    (hf : Set.EqOn f'.val f.val (unitaryCompact ℝ 3))
    (g : Langlands.GeneralLinear 3 ℝ) (hg : g ∈ unitaryCompact ℝ 3) :
    reducedDenominator b c d z * coarseGammaRatio b c d z *
      (∫ x : InversionCoordinates (shape b) blockSwap → ℝ,
        f'.val (inversionIntegralArgument (B := shape b) blockSwap x g) ∂(Measure.pi fun _ => μ.measure)) =
      haarPhase μ c d * reducedNumerator b c d f g z := by
  have hphase : haarPhase μ c' d' = haarPhase μ c d := by
    rw [haarPhase, haarPhase, pairParity_A_eq hc hd, pairParity_B_eq hc]
  have hΓ := reciprocalGamma_shift hc hd hgap
  have hΓ₀ : reciprocalGamma b c d z ≠ 0 := by rw [← hΓ]; exact reciprocalGamma_ne_zero hpos
  obtain ⟨_, hD⟩ := reducedDenominator_spec hw hcenter
  have hN := reducedNumerator_spec hw hcenter f g z
  have hmap := entireMap_eqOn_of_shift hc hd hgap hf hg
  rw [integral_eq_entireMap b μ c' d' hpos him f' g, hphase, hΓ, hmap]
  apply mul_left_cancel₀ (pow_ne_zero (poleOrder b c d) hz)
  rw [mul_left_comm _ (haarPhase μ c d), ← hN, evalAt_apply]
  field_simp [hΓ₀]
  rw [hD z]
  ring

end RealMixedPair
end Langlands.NormalizedIntertwining.Archimedean
