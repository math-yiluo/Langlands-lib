import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Pointwise limits of derivatives with a continuously differentiable limit -/

set_option autoImplicit false

namespace Langlands.Analysis

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If continuously differentiable functions converge pointwise to a continuously
differentiable function and their derivatives converge pointwise to a continuous
function, the latter limit is the derivative of the former. -/
def PointwiseDerivativeLimitStatement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : Prop :=
  ∀ (f : ℕ → ℝ → E) (g h : ℝ → E),
    (∀ n, ContDiff ℝ 1 (f n)) → ContDiff ℝ 1 g → Continuous h →
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    (∀ x, Tendsto (fun n => deriv (f n) x) atTop (𝓝 (h x))) →
    ∀ x, HasDerivAt g (h x) x

theorem pointwiseDerivativeLimit : PointwiseDerivativeLimitStatement (E := E) := by
  intro f g h hf hg hh hlim hdlim
  let S (k : ℕ) : Set ℝ := {x | ∀ n, ‖deriv (f n) x‖ ≤ (k : ℝ)}
  have hclosed (k : ℕ) : IsClosed (S k) := by
    have hS : S k = ⋂ n : ℕ, {x | ‖deriv (f n) x‖ ≤ (k : ℝ)} := by
      ext x
      simp [S]
    rw [hS]
    exact isClosed_iInter fun n => isClosed_le (hf n).continuous_deriv_one.norm continuous_const
  have hcover : ⋃ k, S k = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨C, hC⟩ :=
      (Metric.isBounded_range_of_tendsto _ (hdlim x)).exists_norm_le
    obtain ⟨k, hk⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨k, fun n => (hC _ (mem_range_self n)).trans hk⟩
  have hdense : Dense (⋃ k, interior (S k)) :=
    dense_iUnion_interior_of_closed hclosed hcover
  have hlocal (x : ℝ) (hx : x ∈ ⋃ k, interior (S k)) : HasDerivAt g (h x) x := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hk
    have hFTC (y : ℝ) (hy : y ∈ Metric.ball x r) : g y - g x = ∫ z in x..y, h z := by
      have hxy : uIoc x y ⊆ S k :=
        uIoc_subset_uIcc.trans
          (((convex_ball x r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hy).trans
            (hball.trans interior_subset))
      have hconv := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := x) (b := y) (f := h) (F := fun n => deriv (f n))
        (fun _ => (k : ℝ))
        (Eventually.of_forall fun n => (hf n).continuous_deriv_one.aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun z hz => hxy hz n)
        intervalIntegrable_const
        (ae_of_all _ fun z _ => hdlim z)
      have hfFTC (n : ℕ) : (∫ z in x..y, deriv (f n) z) = f n y - f n x :=
        intervalIntegral.integral_deriv_eq_sub
          (fun z _ => (hf n).differentiable one_ne_zero z)
          ((hf n).continuous_deriv_one.intervalIntegrable _ _)
      rw [show (fun n => ∫ z in x..y, deriv (f n) z) = fun n => f n y - f n x
        from funext hfFTC] at hconv
      exact tendsto_nhds_unique ((hlim y).sub (hlim x)) hconv
    have hderiv : HasDerivAt (fun y => ∫ z in x..y, h z) (h x) x :=
      intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
        hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
    apply (hderiv.add_const (g x)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    rw [← hFTC y hy, sub_add_cancel]
  have heq : EqOn (deriv g) h (⋃ k, interior (S k)) := fun x hx => (hlocal x hx).deriv
  have hclosedEq : IsClosed {x | deriv g x = h x} := isClosed_eq hg.continuous_deriv_one hh
  have hall := closure_minimal heq hclosedEq
  rw [hdense.closure_eq] at hall
  intro x
  have hx : deriv g x = h x := hall (mem_univ x)
  rw [← hx]
  exact (hg.differentiable one_ne_zero x).hasDerivAt

end Langlands.Analysis
