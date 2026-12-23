import Langlands.Analysis.DominatedHolomorphicIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Boundary values of exponential differences in Jacquet integrals -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open MeasureTheory Complex Filter Set Metric
open scoped Topology

variable {X : Type*} [MeasurableSpace X]

/-- Integrability after cancellation, and one weighted absolute moment. -/
structure DifferenceBounds (μ : Measure X) (A B : X → ℂ) (H L : X → ℝ) : Prop where
  left : Measurable A
  right : Measurable B
  height : Measurable H
  shifted : Measurable L
  pos : ∀ x, 0 ≤ H x
  pos' : ∀ x, 0 ≤ L x
  diff : Integrable (fun x => A x - B x) μ
  moment : Integrable (fun x => |H x - L x| * ‖B x‖) μ

namespace DifferenceBounds

variable {μ : Measure X} {A B : X → ℂ} {H L : X → ℝ}

def integrand (A B : X → ℂ) (H L : X → ℝ) (z : ℂ) (x : X) : ℂ :=
  exp (-z * (H x : ℂ)) * A x - exp (-z * (L x : ℂ)) * B x

private theorem exp_bound {z : ℂ} (hz : 0 ≤ z.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖exp (-z * (u : ℂ))‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff, mul_re, ofReal_im, ofReal_re, mul_zero, sub_zero, neg_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu

private theorem sub_bound {z w : ℂ} (hz : ‖exp z‖ ≤ 1) (hw : ‖exp w‖ ≤ 1) :
    ‖exp z - exp w‖ ≤ 2 * ‖z - w‖ := by
  rcases le_total ‖z - w‖ 1 with h | h
  · rw [show exp z - exp w = exp w * (exp (z - w) - 1) by
      rw [mul_sub, ← exp_add, add_sub_cancel, mul_one], norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (norm_exp_sub_one_le h)
  · exact (norm_sub_le _ _).trans (by linarith)

private def bound (A B : X → ℂ) (H L : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  ‖A x - B x‖ + 2 * r * (|H x - L x| * ‖B x‖)

variable (h : DifferenceBounds μ A B H L)

include h in
private theorem norm_le {r : ℝ} {z : ℂ} (hz : 0 ≤ z.re) (hr : ‖z‖ ≤ r) (x : X) :
    ‖integrand A B H L z x‖ ≤ bound A B H L r x := by
  have h₁ := exp_bound hz (h.pos x)
  have h₂ := exp_bound hz (h.pos' x)
  have hs := sub_bound h₁ h₂
  rw [← mul_sub, ← ofReal_sub, norm_mul, norm_neg, norm_real, Real.norm_eq_abs] at hs
  unfold integrand bound
  rw [show exp (-z * (H x : ℂ)) * A x - exp (-z * (L x : ℂ)) * B x =
    exp (-z * (H x : ℂ)) * (A x - B x) +
      (exp (-z * (H x : ℂ)) - exp (-z * (L x : ℂ))) * B x by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h₁
  · rw [norm_mul, ← mul_assoc (2 * r)]
    refine mul_le_mul_of_nonneg_right (hs.trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    gcongr

include h in
private theorem int_bound (r : ℝ) : Integrable (bound A B H L r) μ :=
  h.diff.norm.add (h.moment.const_mul (2 * r))

include h in
private theorem meas (z : ℂ) : AEStronglyMeasurable (integrand A B H L z) μ := by
  have hA := h.left
  have hB := h.right
  have hH := h.height
  have hL := h.shifted
  apply Measurable.aestronglyMeasurable
  unfold integrand
  fun_prop

omit [MeasurableSpace X] in
private theorem diff_z (A B : X → ℂ) (H L : X → ℝ) (x : X) :
    Differentiable ℂ (fun z => integrand A B H L z x) := by
  unfold integrand
  fun_prop

include h in
theorem analytic : AnalyticOnNhd ℂ (fun z => ∫ x, integrand A B H L z x ∂μ)
    {z : ℂ | 0 < z.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  apply DifferentiableOn.analyticOnNhd _ ho
  apply (Langlands.Analysis.dominatedHolomorphicIntegral μ _ _ h.meas
    (.of_forall fun x => (diff_z A B H L x).differentiableOn) ?_).2
  intro z hz
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho z hz
  refine ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)],
    _, h.int_bound (r + ‖z‖), ?_⟩
  filter_upwards with x w hw
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hw
  apply h.norm_le (le_of_lt (hb hw)) _ x
  rw [Metric.mem_ball, dist_eq_norm] at hw
  exact (norm_le_norm_sub_add w z).trans (add_le_add_left hw.le _)

include h in
theorem continuous_zero : ContinuousWithinAt (fun z => ∫ x, integrand A B H L z x ∂μ)
    {z : ℂ | 0 < z.re} 0 := by
  apply continuousWithinAt_of_dominated (.of_forall h.meas) _ (h.int_bound 1)
    (.of_forall fun x => (diff_z A B H L x).continuous.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz hz'
  exact .of_forall (h.norm_le (le_of_lt hz) (mem_ball_zero_iff.mp hz').le)

include h in
/-- Agreement on a germ in the right half-plane determines the boundary value. -/
theorem boundary {J : ℂ → ℂ} (hJ : AnalyticOnNhd ℂ J {z : ℂ | 0 < z.re})
    (hc : ContinuousWithinAt J {z : ℂ | 0 < z.re} 0) {p : ℂ} (hp : 0 < p.re)
    (he : J =ᶠ[𝓝 p] fun z => ∫ x, integrand A B H L z x ∂μ) :
    J 0 = ∫ x, A x - B x ∂μ := by
  have heq := hJ.eqOn_of_preconnected_of_eventuallyEq h.analytic
    (convex_halfSpace_re_gt 0).isPreconnected (show p ∈ {z : ℂ | 0 < z.re} from hp) he
  have hcl : (0 : ℂ) ∈ closure {z : ℂ | 0 < z.re} := by simp
  have hh := (hc.sub h.continuous_zero).eq_const_of_mem_closure (c := 0) hcl
    (fun z hz => sub_eq_zero.mpr (heq hz))
  simpa [integrand] using sub_eq_zero.mp hh

end DifferenceBounds
end Langlands.Endoscopy.GenericIntertwining.RootFourier
