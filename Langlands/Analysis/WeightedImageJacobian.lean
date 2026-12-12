import Mathlib.MeasureTheory.Function.Jacobian

/-! # A weighted upper bound for integrals over differentiable images -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]

/-- Integrating a nonnegative measurable weight on the image of a
differentiable map is bounded by the Jacobian integral in the source. -/
def WeightedImageJacobianStatement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] : Prop :=
  ∀ (s : Set E) (f : E → E) (D : E → E →L[ℝ] E),
    MeasurableSet s → Measurable f → (∀ x ∈ s, HasFDerivWithinAt f (D x) s x) →
    ∀ g : E → ℝ≥0∞, Measurable g →
      (∫⁻ y in f '' s, g y ∂μ) ≤ ∫⁻ x in s, ENNReal.ofReal |(D x).det| * g (f x) ∂μ

theorem weightedImageJacobian : WeightedImageJacobianStatement μ := by
  intro s f D hs hf hD g hg
  let w (x : E) := ENNReal.ofReal |(D x).det|
  have hw : AEMeasurable w (μ.restrict s) := aemeasurable_ofReal_abs_det_fderivWithin μ hs hD
  have hcompare : μ.restrict (f '' s) ≤ Measure.map f ((μ.restrict s).withDensity w) := by
    refine Measure.le_iff.mpr fun t ht => ?_
    rw [Measure.restrict_apply ht, Measure.map_apply hf ht, withDensity_apply _ (hf ht),
      Measure.restrict_restrict (hf ht), inter_comm t, ← image_inter_preimage,
      inter_comm (f ⁻¹' t) s]
    exact addHaar_image_le_lintegral_abs_det_fderiv μ (hs.inter (hf ht))
      (fun x hx => (hD x hx.1).mono inter_subset_left)
  calc
    _ ≤ ∫⁻ y, g y ∂Measure.map f ((μ.restrict s).withDensity w) :=
      lintegral_mono' hcompare le_rfl
    _ = _ := by
      rw [lintegral_map hg hf]
      exact lintegral_withDensity_eq_lintegral_mul₀ hw (hg.comp hf).aemeasurable

end Langlands.Analysis
