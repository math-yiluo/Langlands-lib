import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairGammaMap
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairEntireNumerator

/-! Removal of the central vanishing factor in both mixed-size real swaps. -/

noncomputable section

open scoped Classical

namespace Langlands.NormalizedIntertwining.Archimedean
namespace RealMixedPair

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair RealBlockMultiplierAnalytic
open RealExponentDeformation (evalAt evalAt_apply)

/-- Source of the mixed-size swap. `true` places the size-two block first. -/
def source (sizeTwoFirst : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : List RealBlock :=
  if sizeTwoFirst then lDC c d else lCD c d

/-- The expanded character target of the mixed-size swap. -/
def expandedTarget (sizeTwoFirst : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : List RealBlock :=
  if sizeTwoFirst then lP c d else lQ c d

/-- The relative exponent of the two inducing blocks in their source order. -/
def relativeExponent (sizeTwoFirst : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : ℂ :=
  if sizeTwoFirst then d.exponent - c.exponent else c.exponent - d.exponent

/-- The first character Gamma argument in each orientation. -/
def firstArgument (sizeTwoFirst : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : ℂ :=
  if sizeTwoFirst then realCharacterGammaArgument (chB d) c else realCharacterGammaArgument c (chA d)

/-- The second character Gamma argument in each orientation. -/
def secondArgument (sizeTwoFirst : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : ℂ :=
  if sizeTwoFirst then realCharacterGammaArgument (chA d) c else realCharacterGammaArgument c (chB d)

/-- The product of the unshifted reciprocal Gamma factors of the two crossings. -/
def reciprocalGamma (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (z : ℂ) : ℂ :=
  gammaReal.denominator (firstArgument b c d + z) * gammaReal.denominator (secondArgument b c d + z)

/-- Tests for a pole in the first unshifted Gamma factor. For positive absolute
induction weight and nonnegative real relative exponent, this is the vanishing
order at zero of `reciprocalGamma`. -/
def poleOrder (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : ℕ :=
  if gammaReal.IsPole (firstArgument b c d) then 1 else 0

/-- The ratio of the two coarse reciprocal complex Gamma factors at arguments
differing by one. -/
def coarseGammaRatio (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (z : ℂ) : ℂ :=
  (relativeExponent b c d + (d.weight.natAbs : ℂ) / 2 + z) / (2 * (Real.pi : ℂ))

/-- The entire crossing map in either source order. -/
def entireMap (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (z : ℂ) :
    KF 3 (source b c d) →ₗ[ℂ] KF 3 (expandedTarget b c d) :=
  match b with
  | true => RealMixedPairGammaMap.inducedFirst c d z
  | false => RealMixedPairGammaMap.characterFirst c d z

theorem entireMap_analytic (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (w : ℂ)
    (f : KF 3 (source b c d)) : IsWeaklyAnalyticAt (fun z => entireMap b c d z f) w := by
  cases b
  · exact RealMixedPairGammaMap.characterFirst_analytic c d w f
  · exact RealMixedPairGammaMap.inducedFirst_analytic c d w f

private theorem entireMap_zero_of_pole {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    (hd : 0 < d.weight.natAbs) (hz : 0 ≤ (relativeExponent b c d).re)
    (hp : gammaReal.IsPole (firstArgument b c d)) (f : KF 3 (source b c d)) : entireMap b c d 0 f = 0 := by
  cases b
  · exact RealMixedPairGammaMap.characterFirst_zero_of_pole c d hd hz hp f
  · exact RealMixedPairGammaMap.inducedFirst_zero_of_pole c d hd hz hp f

/-- The `poleOrder`-fold divided slope at zero of the unshifted reciprocal Gamma
product. For positive absolute induction weight and nonnegative real relative
exponent, `reducedDenominator_spec` proves that this factors out the full
vanishing order at zero. -/
def reducedDenominator (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : ℂ → ℂ :=
  divideAtZero (poleOrder b c d) (reciprocalGamma b c d)

/-- The `poleOrder`-fold divided slope at zero of a scalar numerator coefficient. -/
def reducedNumerator (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (f : KF 3 (source b c d)) (g : Langlands.GeneralLinear 3 ℝ) : ℂ → ℂ :=
  divideAtZero (poleOrder b c d) (fun z => coarseGammaRatio b c d z *
    evalAt (expandedTarget b c d) g (entireMap b c d z f))

private theorem reciprocalGamma_differentiable (b : Bool) (c : RealCharacterData)
    (d : ComplexCharacterData) : Differentiable ℂ (reciprocalGamma b c d) :=
  (gammaReal.entire.comp (differentiable_id.const_add _)).mul
    (gammaReal.entire.comp (differentiable_id.const_add _))

theorem reducedDenominator_differentiable (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) :
    Differentiable ℂ (reducedDenominator b c d) :=
  divideAtZero_differentiable _ (reciprocalGamma_differentiable b c d)

theorem reducedNumerator_differentiable (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (f : KF 3 (source b c d)) (g : Langlands.GeneralLinear 3 ℝ) :
    Differentiable ℂ (reducedNumerator b c d f g) := by
  apply divideAtZero_differentiable
  have hP : Differentiable ℂ (coarseGammaRatio b c d) := by unfold coarseGammaRatio; fun_prop
  exact hP.mul fun z => (entireMap_analytic b c d z f (evalAt _ g)).differentiableAt

private theorem secondArgument_re_pos {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    (hd : 0 < d.weight.natAbs) (hz : 0 ≤ (relativeExponent b c d).re) :
    0 < (secondArgument b c d).re := by
  have hd' : (0 : ℝ) < d.weight.natAbs := by exact_mod_cast hd
  cases b
  · change 0 ≤ (c.exponent - d.exponent).re at hz
    change 0 < (realCharacterGammaArgument c (chB d)).re
    have hp : (0 : ℤ) ≤ pairParity (chB d) c := (pairParity_eq (chB d) c).elim
      (fun h => by rw [h]) (fun h => by rw [h]; decide)
    have hp' : (0 : ℝ) ≤ (pairParity (chB d) c : ℤ) := by exact_mod_cast hp
    simp only [realCharacterGammaArgument, chB_exponent, Complex.sub_re, Complex.add_re,
      Complex.div_ofNat_re, Complex.natCast_re, Complex.intCast_re] at hz ⊢
    linarith
  · change 0 ≤ (d.exponent - c.exponent).re at hz
    change 0 < (realCharacterGammaArgument (chA d) c).re
    have hp : (0 : ℤ) ≤ pairParity c (chA d) := (pairParity_eq c (chA d)).elim
      (fun h => by rw [h]) (fun h => by rw [h]; decide)
    have hp' : (0 : ℝ) ≤ (pairParity c (chA d) : ℤ) := by exact_mod_cast hp
    simp only [realCharacterGammaArgument, chA_exponent, Complex.sub_re, Complex.add_re,
      Complex.div_ofNat_re, Complex.natCast_re, Complex.intCast_re] at hz ⊢
    linarith

/-- The reduced denominator is regular at the center and recovers the character product
when multiplied by the power at that center. -/
theorem reducedDenominator_spec {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    (hd : 0 < d.weight.natAbs) (hz : 0 ≤ (relativeExponent b c d).re) :
    reducedDenominator b c d 0 ≠ 0 ∧
      ∀ z, reciprocalGamma b c d z = z ^ poleOrder b c d * reducedDenominator b c d z := by
  let a := firstArgument b c d
  let a' := secondArgument b c d
  obtain ⟨Q, hQ, hQ₀, hfactor⟩ := gammaReal_translate_factor a
  let H (z : ℂ) := Q z * gammaReal.denominator (a' + z)
  have hH : ContinuousAt H 0 := hQ.continuousAt.mul
    (gammaReal.entire.comp (differentiable_id.const_add _)).continuous.continuousAt
  have hH₀ : H 0 ≠ 0 := mul_ne_zero hQ₀ (by
    simp only [add_zero]
    exact inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (secondArgument_re_pos hd hz)))
  have hf (z : ℂ) : reciprocalGamma b c d z = z ^ poleOrder b c d * H z := by
    change gammaReal.denominator (a + z) * gammaReal.denominator (a' + z) = _
    rw [hfactor]
    simp only [poleOrder, a, H, mul_assoc]
  obtain ⟨hv, h⟩ := divideAtZero_spec _ (reciprocalGamma_differentiable b c d) hH (.of_forall hf)
  refine ⟨?_, h⟩
  unfold reducedDenominator
  rwa [hv]

/-- The same central power divides each coefficient of the entire numerator. -/
theorem reducedNumerator_spec {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    (hd : 0 < d.weight.natAbs) (hz : 0 ≤ (relativeExponent b c d).re)
    (f : KF 3 (source b c d)) (g : Langlands.GeneralLinear 3 ℝ) (z : ℂ) :
    coarseGammaRatio b c d z * evalAt (expandedTarget b c d) g (entireMap b c d z f) =
      z ^ poleOrder b c d * reducedNumerator b c d f g z := by
  by_cases hp : gammaReal.IsPole (firstArgument b c d)
  · let Q (z : ℂ) := coarseGammaRatio b c d z * evalAt (expandedTarget b c d) g (entireMap b c d z f)
    have hQ : Q 0 = 0 := by simp [Q, entireMap_zero_of_pole hd hz hp f]
    simpa [Q, reducedNumerator, poleOrder, hp, divideAtZero, smul_eq_mul] using
      (sub_smul_dslope_of_zero hQ z).symm
  · simp [reducedNumerator, poleOrder, hp, divideAtZero]

end RealMixedPair
end Langlands.NormalizedIntertwining.Archimedean
