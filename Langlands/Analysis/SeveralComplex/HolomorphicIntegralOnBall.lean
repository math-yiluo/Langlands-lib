import Langlands.Analysis.SeveralComplex.ParametricIntegral

/-! # Differentiation of a dominated holomorphic integral on a ball -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Metric Topology

namespace Langlands.Analysis.SeveralComplex

/-- Integrating a pointwise holomorphic family on a ball with an integrable bound
gives a function complex differentiable at the center. -/
theorem differentiableAt_integral_of_integrable_bound_on_ball {m : ℕ} {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (f : (Fin m → ℂ) → X → ℂ) {s₀ : Fin m → ℂ}
    {ε : ℝ} (hε : 0 < ε) (hf : ∀ x, DifferentiableOn ℂ (fun s => f s x) (ball s₀ ε))
    {b : X → ℝ} (hb : Integrable b μ)
    (hfb : ∀ s ∈ ball s₀ ε, AEStronglyMeasurable (f s) μ ∧ ∀ x, ‖f s x‖ ≤ b x) :
    DifferentiableAt ℂ (fun s => ∫ x, f s x ∂μ) s₀ := by
  set r := ε / 4 with hrdef
  have hr : 0 < r := by positivity
  have hrε : ball s₀ r ⊆ ball s₀ ε := ball_subset_ball (by linarith)
  have hsub (s : Fin m → ℂ) (hs : s ∈ ball s₀ r) : closedBall s r ⊆ ball s₀ ε := by
    intro t ht
    rw [mem_closedBall] at ht
    rw [mem_ball] at hs ⊢
    calc dist t s₀ ≤ dist t s + dist s s₀ := dist_triangle t s s₀
      _ < ε := by linarith
  have hs₀b := hfb s₀ (mem_ball_self hε)
  have hd : HasFDerivAt (fun s => ∫ x, f s x ∂μ)
      (∫ x, fderiv ℂ (fun s => f s x) s₀ ∂μ) s₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun s x => fderiv ℂ (fun t => f t x) s) (bound := fun x => b x / r)
      (ball_mem_nhds s₀ hr) ?_ ?_ ?_ ?_ (hb.div_const r) ?_
    · exact Filter.eventually_of_mem (ball_mem_nhds s₀ hε) fun s hs => (hfb s hs).1
    · exact hb.mono' hs₀b.1 (Filter.Eventually.of_forall hs₀b.2)
    · exact aestronglyMeasurable_fderiv f hr (fun s hs => (hfb s (hrε hs)).1)
        (fun x => (hf x _ (mem_ball_self hε)).differentiableAt (ball_mem_nhds s₀ hε))
    · exact Filter.Eventually.of_forall fun x s hs =>
        norm_fderiv_le isOpen_ball (hf x) hr (hsub s hs)
          (fun t ht => (hfb t (hsub s hs ht)).2 x)
    · exact Filter.Eventually.of_forall fun x s hs =>
        ((hf x s (hrε hs)).differentiableAt (isOpen_ball.mem_nhds (hrε hs))).hasFDerivAt
  exact hd.differentiableAt

end Langlands.Analysis.SeveralComplex
