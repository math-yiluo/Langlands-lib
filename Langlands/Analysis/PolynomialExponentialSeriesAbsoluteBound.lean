import Langlands.Analysis.PolynomialExponentialSeriesCOne
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Uniform absolute bounds for polynomial-exponential series on compact sets -/

noncomputable section

set_option autoImplicit false

open Set BoundedContinuousFunction

namespace Langlands.Analysis

universe u v

private theorem summable_norm_weighted {ι : Type v} [TopologicalSpace ι] {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i‖)) (w : ι →ᵇ ℂ) :
    Summable fun i => ‖w i * f i‖ := by
  refine (hf.mul_left ‖w‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_coe_le_norm w i) (norm_nonneg _)

private def weightedSeriesFunctional {ι : Type v} [TopologicalSpace ι] (f : ι → ℂ)
    (hf : Summable (fun i => ‖f i‖)) : (ι →ᵇ ℂ) →L[ℂ] ℂ := by
  let T : (ι →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑' i, w i * f i
      map_add' := fun a b => by
        simp only [coe_add, Pi.add_apply, add_mul]
        exact (summable_norm_weighted hf a).of_norm.tsum_add (summable_norm_weighted hf b).of_norm
      map_smul' := fun c a => by
        simp only [coe_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
        rw [tsum_mul_left] }
  refine T.mkContinuous (∑' i, ‖f i‖) fun w => ?_
  change ‖∑' i, w i * f i‖ ≤ _
  apply (norm_tsum_le_tsum_norm (summable_norm_weighted hf w)).trans
  rw [mul_comm, ← tsum_mul_left]
  refine (summable_norm_weighted hf w).tsum_le_tsum (fun i => ?_) (hf.mul_left ‖w‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_coe_le_norm w i) (norm_nonneg _)

private theorem tsum_norm_le_norm_weightedSeriesFunctional {ι : Type v} [TopologicalSpace ι]
    [DiscreteTopology ι] (f : ι → ℂ) (hf : Summable fun i => ‖f i‖) :
    (∑' i, ‖f i‖) ≤ ‖weightedSeriesFunctional f hf‖ := by
  let w₀ (i : ι) : ℂ := (starRingEnd ℂ (f i)) / (‖f i‖ : ℂ)
  have hw₀ (i : ι) : ‖w₀ i‖ ≤ 1 := by
    rw [show ‖w₀ i‖ = ‖f i‖ / ‖f i‖ by simp [w₀]]
    exact div_self_le_one _
  let w := ofNormedAddCommGroupDiscrete w₀ 1 hw₀
  have hw : ‖w‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr hw₀
  have hv (i : ι) : w i * f i = (‖f i‖ : ℂ) := by
    change (starRingEnd ℂ (f i) / (‖f i‖ : ℂ)) * f i = _
    by_cases h : f i = 0
    · simp [h]
    rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (f i)) (f i), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  have hEval : weightedSeriesFunctional f hf w = ((∑' i, ‖f i‖ : ℝ) : ℂ) := by
    change (∑' i, w i * f i) = _
    rw [tsum_congr hv, Complex.ofReal_tsum]
  have he := (weightedSeriesFunctional f hf).le_opNorm w
  rw [hEval, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at he
  exact he.trans (mul_le_of_le_one_right (norm_nonneg _) hw)

/-- The absolute sums of an absolutely convergent polynomial-exponential
series with bounded degrees and imaginary frequencies are bounded on
compact subsets of its open domain of convergence. -/
def PolynomialExponentialSeriesAbsoluteBoundStatement : Prop :=
  ∀ (σ : Type u) [Fintype σ] (ι : Type v) (p : ι → MvPolynomial σ ℂ) (z : ι → σ → ℂ)
    (d : ℕ) (B : ℝ), (∀ i, (p i).totalDegree ≤ d) → 0 ≤ B →
    (∀ i k, |(z i k).im| ≤ B) →
    ∀ U : Set (σ → ℝ), IsOpen U →
      let F (i : ι) (x : σ → ℝ) := (p i).eval (fun k => (x k : ℂ)) *
        Complex.exp (∑ k, z i k * (x k : ℂ))
      (∀ a ∈ U, Summable fun i => ‖F i a‖) →
      ∀ K ⊆ U, IsCompact K →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, (∑' i, ‖F i x‖) ≤ C

set_option maxHeartbeats 650000 in
theorem polynomialExponentialSeriesAbsoluteBound :
    PolynomialExponentialSeriesAbsoluteBoundStatement.{u, v} := by
  intro σ _ ι p z d B hp hB hz U hU F hAbs K hKU hK
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let T (x : K) := weightedSeriesFunctional (fun i => F i x.val) (hAbs x.val (hKU x.property))
  have hcont (w : ι →ᵇ ℂ) : ContinuousOn (fun x => ∑' i, w i * F i x) U := by
    have hdeg (i : ι) : ((w i) • p i).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_smul_le _ _).trans (hp i)
    have hweighted (i : ι) (x : σ → ℝ) :
        (((w i) • p i).eval fun k => (x k : ℂ)) *
          Complex.exp (∑ k, z i k * (x k : ℂ)) = w i * F i x := by
      simp only [F, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_assoc]
    have hnorm (x : σ → ℝ) (hx : x ∈ U) :
        Summable fun i => ‖(((w i) • p i).eval fun k => (x k : ℂ)) *
          Complex.exp (∑ k, z i k * (x k : ℂ))‖ := by
      simp only [hweighted]
      exact summable_norm_weighted (hAbs x hx) w
    simpa only [hweighted] using (polynomialExponentialSeriesCOne σ ι
      (fun i => (w i) • p i) z d B hdeg hB hz U hU hnorm).1.continuousOn
  obtain ⟨A, hA⟩ := banach_steinhaus (g := T) (fun w => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hcont w).mono hKU)
    exact ⟨C, fun x => hC x.val x.property⟩)
  refine ⟨max A 0, le_max_right _ _, fun x hx => ?_⟩
  exact (tsum_norm_le_norm_weightedSeriesFunctional (fun i => F i x) (hAbs x (hKU hx))).trans
    ((hA ⟨x, hx⟩).trans (le_max_left _ _))

end Langlands.Analysis
