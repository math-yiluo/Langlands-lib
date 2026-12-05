import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Cauchy integrals with a complex spectral parameter

When the real parts of the sample parameters are bounded above, the
integral against an integrable density is holomorphic to the right of that
bound. The supporting measure can have infinite total mass.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrate a density against the Cauchy kernel at a complex spectral parameter. -/
def complexSpectralCauchyIntegral (μ : Measure X) (p g : X → ℂ) (z : ℂ) : ℂ :=
  ∫ x, g x / (z - p x) ∂μ

private theorem re_sub_le_norm_sub (z v : ℂ) {B : ℝ} (hv : v.re ≤ B) :
    z.re - B ≤ ‖z - v‖ :=
  calc
    z.re - B ≤ (z - v).re := by rw [Complex.sub_re]; linarith
    _ ≤ |(z - v).re| := le_abs_self _
    _ ≤ ‖z - v‖ := Complex.abs_re_le_norm _

theorem integrable_complexSpectralCauchyIntegrand {p g : X → ℂ} (hp : Measurable p)
    (hg : Integrable g μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, (p x).re ≤ B) {z : ℂ}
    (hz : B < z.re) : Integrable (fun x => g x / (z - p x)) μ := by
  refine (hg.norm.div_const (z.re - B)).mono'
    (hg.aemeasurable.div (measurable_const.sub hp).aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hB] with x hx
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hz)
    (re_sub_le_norm_sub z (p x) hx)

/-- A bound for the real parts of the sample parameters gives a half-plane of
holomorphy for the weighted integral. The differentiation bound uses the
square of the reciprocal of the real gap. -/
theorem differentiableOn_complexSpectralCauchyIntegral {p g : X → ℂ} (hp : Measurable p)
    (hg : Integrable g μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, (p x).re ≤ B) :
    DifferentiableOn ℂ (complexSpectralCauchyIntegral μ p g) {z | B < z.re} := by
  intro z hz
  change B < z.re at hz
  let δ := (z.re - B) / 2
  let U : Set ℂ := {w | B + δ < w.re}
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hzU : z ∈ U := by change B + δ < z.re; dsimp [δ]; linarith
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzU
  have hgap (x : X) (hx : (p x).re ≤ B) (w : ℂ) (hw : w ∈ U) :
      δ ≤ ‖w - p x‖ := by
    change B + δ < w.re at hw
    exact (show δ ≤ w.re - B by linarith).trans (re_sub_le_norm_sub w (p x) hx)
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun x => g x / (w - p x)) μ :=
    (hg.aemeasurable.div (measurable_const.sub hp).aemeasurable).aestronglyMeasurable
  have hderivMeas : AEStronglyMeasurable (fun x => -g x / (z - p x) ^ 2) μ :=
    (hg.aemeasurable.neg.div
      ((measurable_const.sub hp).pow_const (2 : ℕ)).aemeasurable).aestronglyMeasurable
  have hderivBound : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖-g x / (w - p x) ^ 2‖ ≤ ‖g x‖ / δ ^ 2 := by
    filter_upwards [hB] with x hx w hw
    rw [norm_div, norm_neg, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hδ _)
      (pow_le_pow_left₀ hδ.le (hgap x hx w hw) _)
  have hderiv : ∀ᵐ x ∂μ, ∀ w ∈ U,
      HasDerivAt (fun v => g x / (v - p x)) (-g x / (w - p x) ^ 2) w := by
    filter_upwards [hB] with x hx w hw
    have hne : w - p x ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hgap x hx w hw))
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id w).sub_const (p x)).inv hne).const_mul (g x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall hmeas) (integrable_complexSpectralCauchyIntegrand hp hg hB hz)
    hderivMeas hderivBound (hg.norm.div_const _) hderiv).2.differentiableAt.differentiableWithinAt

end Langlands.Analysis
