import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Boundaries of ball sections along linear graphs

A linear graph meets the boundary of a positive-radius Euclidean ball
on a Haar-null subset of the base. This gives the boundary avoidance
condition for linear pole heights in a sliced contour integral.
-/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The graph of a continuous real linear height, with the Euclidean product norm. -/
def linearHeightGraph (ℓ : W →L[ℝ] ℝ) : W →L[ℝ] WithLp 2 (W × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ W).prod ℓ)

theorem linearHeightGraph_apply (ℓ : W →L[ℝ] ℝ) (w : W) :
    linearHeightGraph ℓ w = WithLp.toLp 2 (w, ℓ w) := rfl

theorem norm_sq_linearHeightGraph (ℓ : W →L[ℝ] ℝ) (w : W) :
    ‖linearHeightGraph ℓ w‖ ^ 2 = ‖w‖ ^ 2 + (ℓ w) ^ 2 := by
  rw [linearHeightGraph_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private theorem linearHeightGraph_injective (ℓ : W →L[ℝ] ℝ) :
    Function.Injective (linearHeightGraph ℓ) := by
  intro x y h
  exact congrArg (fun p : WithLp 2 (W × ℝ) => p.fst) h

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The restriction of a positive-radius sphere to a linear height graph has
zero measure in its base coordinates. -/
theorem measure_preimage_sphere_linearHeightGraph (μ : Measure W) [IsAddHaarMeasure μ]
    (ℓ : W →L[ℝ] ℝ) {R : ℝ} (hR : 0 < R) :
    μ ((linearHeightGraph ℓ) ⁻¹' sphere 0 R) = 0 := by
  let e := LinearEquiv.ofInjective (linearHeightGraph ℓ).toLinearMap
    (linearHeightGraph_injective ℓ)
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  rw [show (linearHeightGraph ℓ) ⁻¹' sphere 0 R = e ⁻¹' sphere 0 R by rfl,
    ← Measure.map_apply he isClosed_sphere.measurableSet]
  exact addHaar_sphere_of_ne_zero (μ.map e) 0 hR.ne'

/-- For almost every base point of a ball section, a linear height differs
from both endpoint heights of the section. -/
theorem ae_linearHeight_ne_ballEndpoints (μ : Measure W) [IsAddHaarMeasure μ]
    (ℓ : W →L[ℝ] ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ w ∂(μ.restrict (closedBall (0 : W) R)),
      ℓ w ≠ -√(R ^ 2 - ‖w‖ ^ 2) ∧ ℓ w ≠ √(R ^ 2 - ‖w‖ ^ 2) := by
  have hSphere : ∀ᵐ w ∂μ, linearHeightGraph ℓ w ∉ sphere 0 R := by
    simpa only [ae_iff, not_not, Set.preimage] using measure_preimage_sphere_linearHeightGraph μ ℓ hR
  filter_upwards [ae_restrict_of_ae hSphere, ae_restrict_mem measurableSet_closedBall] with w hw hwR
  have hnorm : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hwR
  have hrad : 0 ≤ R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hheight : (ℓ w) ^ 2 ≠ R ^ 2 - ‖w‖ ^ 2 := by
    intro heq
    apply hw
    rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) hR.le,
      norm_sq_linearHeightGraph, heq]
    ring
  constructor
  · intro heq
    apply hheight
    rw [heq, neg_sq, Real.sq_sqrt hrad]
  · intro heq
    apply hheight
    rw [heq, Real.sq_sqrt hrad]

/-- The boundary avoidance holds simultaneously for any finite family of linear heights. -/
theorem ae_linearHeights_ne_ballEndpoints (μ : Measure W) [IsAddHaarMeasure μ]
    {ι : Type*} (P : Finset ι) (ℓ : ι → W →L[ℝ] ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ w ∂(μ.restrict (closedBall (0 : W) R)), ∀ h ∈ P,
      ℓ h w ≠ -√(R ^ 2 - ‖w‖ ^ 2) ∧ ℓ h w ≠ √(R ^ 2 - ‖w‖ ^ 2) := by
  exact (ae_ball_iff (p := fun w h _ =>
    ℓ h w ≠ -√(R ^ 2 - ‖w‖ ^ 2) ∧ ℓ h w ≠ √(R ^ 2 - ‖w‖ ^ 2))
    P.finite_toSet.countable).2 (fun h _ => ae_linearHeight_ne_ballEndpoints μ (ℓ h) hR)

end Langlands.Analysis
