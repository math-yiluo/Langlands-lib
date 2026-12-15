import Langlands.Analysis.HilbertSchmidtEvaluationProof
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Hilbert–Schmidt smoothing from countably many possible growth bounds -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
open scoped Topology

namespace Langlands.Analysis.OperatorIdeals

universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X : Type v} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

/-- Each output has a continuous representative dominated by one of a fixed
sequence of continuous square-integrable bounds. -/
def HasCountableL2Bounds (T : E →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n) ∧ Integrable (fun x => g n x ^ 2) μ) ∧
    ∀ z, ∃ f : X → ℂ, Continuous f ∧ (T z : X → ℂ) =ᵐ[μ] f ∧ ∃ n, ∀ x, ‖f x‖ ≤ g n x

omit [CompleteSpace E] [μ.IsOpenPosMeasure] in
/-- The implicit constant in a growth estimate may depend on the input. -/
theorem hasCountableL2Bounds_of_growth (T : E →L[ℂ] Lp ℂ 2 μ)
    (g : ℕ → X → ℝ) (hg : ∀ n, Continuous (g n) ∧ Integrable (fun x => g n x ^ 2) μ)
    (h : ∀ z, ∃ f : X → ℂ, Continuous f ∧ (T z : X → ℂ) =ᵐ[μ] f ∧
      ∃ (n : ℕ) (C : ℝ), ∀ x, ‖f x‖ ≤ C * ‖g n x‖) : HasCountableL2Bounds T := by
  refine ⟨fun i x => (i.unpair.1 : ℝ) * ‖g i.unpair.2 x‖, fun i => ⟨continuous_const.mul
    (hg _).1.norm, ?_⟩, fun z => ?_⟩
  · simp only [mul_pow, Real.norm_eq_abs, sq_abs]
    exact ((hg _).2).const_mul _
  · obtain ⟨f, hf, he, n, C, hC⟩ := h z
    obtain ⟨m, hm⟩ := exists_nat_ge C
    refine ⟨f, hf, he, Nat.pair m n, fun x => ?_⟩
    simp only [Nat.unpair_pair]
    exact (hC x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

omit [CompleteSpace E] in
private theorem closed_bound (T : E →L[ℂ] Lp ℂ 2 μ) (f : E → X → ℂ)
    (hc : ∀ z, Continuous (f z)) (he : ∀ z, (T z : X → ℂ) =ᵐ[μ] f z)
    (g : X → ℝ) (hg : Continuous g) : IsClosed {z | ∀ x, ‖f z x‖ ≤ g x} := by
  apply isSeqClosed_iff_isClosed.mp
  intro z a hz h
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp (T.continuous.continuousAt.tendsto.comp h)).exists_seq_tendsto_ae
  have ha : ∀ᵐ x ∂μ, ‖f a x‖ ≤ g x := by
    filter_upwards [hk, he a, ae_all_iff.mpr (fun n => he (z (k n)))] with x hx hax hzx
    rw [← hax]
    apply le_of_tendsto hx.norm
    exact Eventually.of_forall fun n => by
      change ‖T (z (k n)) x‖ ≤ g x
      rw [hzx n]
      exact hz (k n) x
  exact fun x => (isClosed_le (hc a).norm hg).closure_subset (Measure.dense_of_ae ha x)

/-- Baire category turns individual bounds into an integrable bound for the
squared evaluation norms. -/
theorem HasCountableL2Bounds.isHilbertSchmidt {T : E →L[ℂ] Lp ℂ 2 μ}
    (hT : HasCountableL2Bounds T) : IsHilbertSchmidt T := by
  obtain ⟨g, hg, hf⟩ := hT
  choose f hc he hb using hf
  let S := fun n => {z | ∀ x, ‖f z x‖ ≤ g n x}
  have hs : ∀ n, IsClosed (S n) := fun n => closed_bound T f hc he _ (hg n).1
  have hu : ⋃ n, S n = univ := eq_univ_of_forall fun z => mem_iUnion.mpr (hb z)
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hs hu
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let L : X → E →ₗ[ℂ] ℂ := fun x => {
    toFun := fun z => f z x
    map_add' := by
      intro z w
      apply congrFun (((hc (z+w)).ae_eq_iff_eq μ ((hc z).add (hc w))).mp ?_) x
      filter_upwards [he (z+w), he z, he w, Lp.coeFn_add (T z) (T w)] with y h h₁ h₂ h₃
      rw [← h, map_add, h₃]
      exact congrArg₂ (· + ·) h₁ h₂
    map_smul' := by
      intro c z
      apply congrFun (((hc (c • z)).ae_eq_iff_eq μ ((continuous_const (y := c)).smul (hc z))).mp ?_) x
      filter_upwards [he (c • z), he z, Lp.coeFn_smul c (T z)] with y h h₁ h₂
      rw [← h, map_smul, h₂]
      exact congrArg (c • ·) h₁ }
  have hL (x : X) (z : E) (hz : z ∈ closedBall (0 : E) r) : ‖L x z‖ ≤ 2 * g n x := by
    have hza : z + a ∈ closedBall a r := by simpa [mem_closedBall] using hz
    rw [show L x z = L x (z + a) - L x a from by rw [map_add, add_sub_cancel_right], two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hball hza x) (interior_subset ha x))
  let k := fun x => (L x).mkContinuous (2 * g n x / r) (LinearMap.bound_of_ball_bound' hr _ _ (hL x))
  apply (hilbertSchmidtDominatedEvaluation.{u,v,0} E X μ T k
    (fun x => (2 / r)^2 * g n x ^ 2) (((hg n).2).const_mul _) he ?_).1
  refine Eventually.of_forall fun x => ?_
  rw [← mul_pow, div_mul_eq_mul_div]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_bound_of_ball_bound hr _ (k x) (hL x)) 2

end Langlands.Analysis.OperatorIdeals
