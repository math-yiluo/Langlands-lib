import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergence
import Langlands.LocalFactor.Archimedean.GammaSimplePoles
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentNormalization

/-! Comparison of the complex simple-reflection measures, Weyl representatives,
and scalar factors. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean Langlands.NormalizedIntertwining
  Langlands.NormalizedIntertwining.Archimedean
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal (complexSelfDualMeasure)
open BlockShape

private theorem kpComplexSimpleSign {r : ℕ} (i j : Fin r) (k : Fin r → ℤ)
    (s : Fin r → ℂ) :
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s)
        (adjacentDiagonal ℂ i j (-1) 1) = (-1 : ℂ) ^ k i := by
  have hdiag (b : Fin r) :
      adjacentDiagonal ℂ i j (-1) 1 b = if b = i then -1 else 1 := by
    by_cases h : b = i <;> simp [adjacentDiagonal, h]
  unfold principalSeriesCharacter
  rw [Finset.prod_eq_single i]
  · simp [hdiag, kpComplexCharacterFamily, kpComplexCharacter]
  · intro b _ hb
    simp [hdiag, hb, kpComplexCharacterFamily, kpComplexCharacter]
  · simp

set_option maxHeartbeats 900000 in
/-- In the complex singleton induction the integral with a Tits lift and the
self-dual measure for the trace character scaled by `a` differs from the
Kazhdan–Patterson coordinate integral by the diagonal sign and the Haar scale. -/
def KPComplexSimpleIntegralComparisonStatement : Prop :=
  ∀ (m : ℕ) {i j : Fin (m + 1)}, (j : ℕ) = i + 1 →
    ∀ (a : ℂˣ) (π : Blocks ℂ (singletons (m + 1))) (k : Fin (m + 1) → ℤ)
      (s : Fin (m + 1) → ℂ)
      (A : InducedMap (B := singletons (m + 1)) π s
        (permutedBlocks (B := singletons (m + 1)) (Equiv.swap i j) π)
        (permutedParameter (B := singletons (m + 1)) (Equiv.swap i j) s)),
      IsIntertwiningIntegral (B := singletons (m + 1))
        (complexSelfDualMeasure a) (Equiv.swap i j) π s A →
      ∀ f : inducedKFinite (B := singletons (m + 1)) π s,
        f.val ∈ principalSeries ℂ (m + 1) (kpComplexCharacterFamily k s) →
        ∀ g : GeneralLinear (m + 1) ℂ,
          (A.val f).val g = (‖(a : ℂ)‖ : ℂ) * (-1 : ℂ) ^ k i *
            kpComplexIntertwiningIntegral (Equiv.swap i j) f.val g

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chart comparison also allows different presentations of the inducing
character in the standard induced model and in the scalar principal series. -/
theorem kpComplexSimpleIntegralComparison_of_mem (m : ℕ) {i j : Fin (m + 1)}
    (hij : j.val = i.val + 1) (a : ℂˣ) (π : Blocks ℂ (singletons (m + 1)))
    (k : Fin (m + 1) → ℤ) (s t : Fin (m + 1) → ℂ)
    (A : InducedMap (B := singletons (m + 1)) π s
      (permutedBlocks (B := singletons (m + 1)) (Equiv.swap i j) π)
      (permutedParameter (B := singletons (m + 1)) (Equiv.swap i j) s))
    (hA : IsIntertwiningIntegral (B := singletons (m + 1))
      (complexSelfDualMeasure a) (Equiv.swap i j) π s A)
    (f : inducedKFinite (B := singletons (m + 1)) π s)
    (hf : f.val ∈ principalSeries ℂ (m + 1) (kpComplexCharacterFamily k t))
    (g : GeneralLinear (m + 1) ℂ) :
    (A.val f).val g = (‖(a : ℂ)‖ : ℂ) * (-1 : ℂ) ^ k i *
      kpComplexIntertwiningIntegral (Equiv.swap i j) f.val g := by
  have hn : i ≠ j := by omega
  let chart (x : ℂ) := f.val (adjacentSignedChart ℂ i j hn x * g)
  let μ := complexSelfDualMeasure a
  have hchart (x : ℂ) :
      chart x = (-1 : ℂ) ^ k i * f.val
        ((permutation (m + 1) ℂ (simpleReflection i j))⁻¹ *
          Matrix.GeneralLinearGroup.transvection i j hn x * g) := by
    have h := ((mem_principalSeries_iff ℂ _ _ _).mp hf).2
      (adjacentDiagonal ℂ i j (-1) 1) 1
      (permutation (m + 1) ℂ (Equiv.swap i j) *
        Matrix.GeneralLinearGroup.transvection i j hn x * g)
    rw [kpComplexSimpleSign] at h
    simpa [chart, adjacentSignedChart, simpleReflection, Equiv.Perm.inv_def,
      Subgroup.coe_one, mul_assoc] using h
  let := adjacentSwapCoordinatesUnique hij
  let coord := MeasurableEquiv.funUnique
    (InversionCoordinates (singletons (m + 1)) (Equiv.swap i j)) ℂ
  have hcoord : MeasurePreserving coord (Measure.pi fun _ => μ.measure) μ.measure :=
    measurePreserving_adjacentSwapCoordinate ℂ hij μ.measure
  have hfun : adjacentSwapIntegrand ℂ i j f.val g = chart ∘ coord := by
    funext x
    simp only [adjacentSwapIntegrand, Function.comp_apply,
      inv_weyl_mul_inversionRadical_adjacent ℂ hij]
    rfl
  calc
    (A.val f).val g = ∫ x, adjacentSwapIntegrand ℂ i j f.val g x
        ∂(Measure.pi fun _ => μ.measure) := (hA f g).2.symm
    _ = ∫ x, chart x ∂μ.measure := by
      rw [hfun]
      exact hcoord.integral_comp' chart
    _ = (‖(a : ℂ)‖ : ℂ) * (-1 : ℂ) ^ k i *
        kpComplexIntertwiningIntegral (Equiv.swap i j) f.val g := by
      change (∫ x, chart x ∂(‖(a : ℂ)‖₊ • complexStandardMeasure.measure)) = _
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
      simp_rw [hchart, integral_const_mul]
      rw [show Equiv.swap i j = simpleReflection i j from rfl,
        kpComplexIntertwiningIntegral_simpleReflection hij.symm]
      simp only [coe_nnnorm, mul_assoc]
      rfl

set_option backward.isDefEq.respectTransparency false in
theorem kpComplexSimpleIntegralComparison : KPComplexSimpleIntegralComparisonStatement := by
  intro m i j hij a π k s A hA f hf g
  exact kpComplexSimpleIntegralComparison_of_mem m hij a π k s s A hA f hf g

/-- Scaling the complex Gamma argument by the power on the coroot multiplies
the ratio of successive reciprocal factors by that power. -/
theorem kpComplexGammaRatioScale (n : ℕ) (z : ℂ) :
    gammaComplex.denominator (n * z) * gammaComplex.denominator (z + 1) =
      n * gammaComplex.denominator z * gammaComplex.denominator (n * z + 1) := by
  rw [gammaComplex_denominator_recurrence (n * z), gammaComplex_denominator_recurrence z]
  ring

/-- The Jacquet root factor expressed in reciprocal entire Gamma functions.
The epsilon factor here is the standard complex Tate epsilon. -/
theorem kpComplexJacquetRootFactor_eq_denominators (k l : ℤ) (z : ℂ) :
    kpComplexJacquetRootFactor k l z =
      (-1 : ℂ) ^ k * complexTateEpsilon (k - l).natAbs *
        (gammaComplex.denominator (1 - z + ((k - l).natAbs : ℂ) / 2) /
          gammaComplex.denominator (z + ((k - l).natAbs : ℂ) / 2)) := by
  have hd : (l - k).natAbs = (k - l).natAbs := by
    rw [show l - k = -(k - l) by ring, Int.natAbs_neg]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [kpComplexJacquetRootFactor, kpComplexEpsilonFactor, kpComplexLFactor, gammaComplex,
    hd, div_eq_mul_inv, mul_inv_rev, hp, mul_comm, mul_left_comm, mul_assoc]

end Langlands.KazhdanPatterson
