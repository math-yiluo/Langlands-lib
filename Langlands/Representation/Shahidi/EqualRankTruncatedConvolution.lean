import Mathlib.Analysis.Convolution
import Langlands.HarmonicAnalysis.Basic

/-! # The Fourier integral of a convolution truncated to an additive subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open HarmonicAnalysis MeasureTheory

universe u

variable {X : Type u} [AddCommGroup X] [MeasurableSpace X]

/-- In the translated open-cell integral, truncate the convolution kernel
to the additive subgroup used to truncate the Jacquet integral. -/
def truncatedAdditiveConvolution (μ : Measure X) (L : AddSubgroup X)
    (κ φ : X → ℂ) (y : X) : ℂ :=
  ∫ x in (L : Set X), κ x * φ (y - x) ∂μ

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [BorelSpace X]
  [MeasurableAdd₂ X] [MeasurableNeg X]

/-- On a measurable additive subgroup, the integral of the convolution
against the inverse character is the product of the two truncated integrals. -/
theorem integral_truncatedAdditiveConvolution (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant]
    (ψ : UnitaryAdditiveCharacter X) (L : AddSubgroup X) (hL : MeasurableSet (L : Set X))
    (κ φ : X → ℂ) (hκ : IntegrableOn κ (L : Set X) μ) (hφ : IntegrableOn φ (L : Set X) μ) :
    (∫ y in (L : Set X), ψ.complex (-y) * truncatedAdditiveConvolution μ L κ φ y ∂μ) =
      (∫ x in (L : Set X), ψ.complex (-x) * κ x ∂μ) *
        (∫ y in (L : Set X), ψ.complex (-y) * φ y ∂μ) := by
  let w (x : X) := ψ.complex (-x)
  let f := (L : Set X).indicator (fun x => w x * κ x)
  let g := (L : Set X).indicator (fun x => w x * φ x)
  have hw : Continuous w := ψ.continuous_complex.comp continuous_neg
  have hwnorm (x : X) : ‖w x‖ ≤ 1 := (ψ.norm_complex (-x)).le
  have hf : Integrable f μ :=
    (integrable_indicator_iff hL).2
      (Integrable.bdd_mul hκ hw.aestronglyMeasurable (Filter.Eventually.of_forall hwnorm))
  have hg : Integrable g μ :=
    (integrable_indicator_iff hL).2
      (Integrable.bdd_mul hφ hw.aestronglyMeasurable (Filter.Eventually.of_forall hwnorm))
  have he : convolution f g (ContinuousLinearMap.mul ℂ ℂ) μ =
      (L : Set X).indicator (fun y => w y * truncatedAdditiveConvolution μ L κ φ y) := by
    funext y
    rw [convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    by_cases hy : y ∈ (L : Set X)
    · rw [Set.indicator_of_mem hy, truncatedAdditiveConvolution, ← integral_const_mul,
        ← integral_indicator hL]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ (L : Set X)
      · have hyx : y - x ∈ (L : Set X) := L.sub_mem hy hx
        have hmul : w x * w (y - x) = w y := by
          dsimp only [w]
          rw [← AddChar.map_add_eq_mul, ← neg_add, add_comm x, sub_add_cancel]
        simp only [f, g, Set.indicator_of_mem hx, Set.indicator_of_mem hyx, ← hmul]
        ring
      · simp only [f, Set.indicator_of_notMem hx, zero_mul]
    · rw [Set.indicator_of_notMem hy]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      by_cases hx : x ∈ (L : Set X)
      · have hyx : y - x ∉ (L : Set X) := by
          intro h
          exact hy (sub_add_cancel y x ▸ L.add_mem h hx)
        simp only [g, Set.indicator_of_notMem hyx, mul_zero, Pi.zero_apply]
      · simp only [f, Set.indicator_of_notMem hx, zero_mul, Pi.zero_apply]
  calc
    (∫ y in (L : Set X), w y * truncatedAdditiveConvolution μ L κ φ y ∂μ) =
        ∫ y, convolution f g (ContinuousLinearMap.mul ℂ ℂ) μ y ∂μ := by
      rw [he, integral_indicator hL]
    _ = (∫ x in (L : Set X), w x * κ x ∂μ) * (∫ y in (L : Set X), w y * φ y ∂μ) := by
      rw [integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hf hg]
      simp only [ContinuousLinearMap.mul_apply', f, g, integral_indicator hL]

end Langlands.Shahidi
