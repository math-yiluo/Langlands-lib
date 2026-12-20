import Langlands.Global.GeneralLinearResidualDatumOrderedPath

/-! # Exponential evaluations on a ray with decaying Gram coefficients -/
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ℝ → E}

/-- A bounded positive ray whose inner products against each member tend to zero. -/
def HasDecayingGramRay (v : ℝ → E) : Prop :=
  (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖v t‖ ≤ M) ∧
    ∀ r : ℝ, Tendsto (fun t => ⟪v r, v t⟫_ℂ) atTop (𝓝 0)

theorem HasDecayingGramRay.of_bound {A B : ℝ} (ha : 0 < A)
    (hd : ∀ t : ℝ, 0 ≤ t → ‖⟪v t, v t⟫_ℂ‖ ≤ B)
    (hb : ∀ r : ℝ, ∃ D : ℝ, ∀ t : ℝ, ‖⟪v t, v r⟫_ℂ‖ ≤ D * Real.exp (-(t * A))) :
    HasDecayingGramRay v := by
  constructor
  · refine ⟨Real.sqrt B, fun t ht => ?_⟩
    have h := hd t ht
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
    exact Real.le_sqrt_of_sq_le h
  · intro r
    obtain ⟨D, hD⟩ := hb r
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const ha))
    apply squeeze_zero_norm (fun t => (norm_inner_symm _ _).le.trans (hD t))
    simpa only [mul_zero, Function.comp_def, id_eq] using he.const_mul D

theorem HasDecayingGramRay.reverse (h : HasDecayingGramRay v)
    (hs : ∀ r t, ⟪v (-r), v (-t)⟫_ℂ = ⟪v t, v r⟫_ℂ) :
    HasDecayingGramRay (fun t => v (-t)) := by
  obtain ⟨⟨M, hM⟩, h⟩ := h
  constructor
  · refine ⟨M, fun t ht => ?_⟩
    have hn := congrArg (RCLike.re (K := ℂ)) (hs t t)
    simp only [inner_self_eq_norm_sq] at hn
    exact (le_of_sq_le_sq hn.le (norm_nonneg _)).trans (hM t ht)
  · intro r
    simp_rw [hs]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [← norm_inner_symm (v r)]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (h r)

variable [CompleteSpace E]

theorem HasDecayingGramRay.weak (h : HasDecayingGramRay v) (x : E) :
    Tendsto (fun t => ⟪x, v t⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨⟨M, hM⟩, h⟩ := h
  have hm : 0 < M + 1 := by linarith [(norm_nonneg _).trans (hM 0 le_rfl)]
  let W := Submodule.span ℂ (range v)
  let U := W.topologicalClosure
  have : CompleteSpace U := W.isClosed_topologicalClosure.completeSpace_coe
  have hspan (y : E) (hy : y ∈ W) : Tendsto (fun t => ⟪y, v t⟫_ℂ) atTop (𝓝 0) := by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨r, rfl⟩ := hy; exact h r
    | zero => simp
    | add y z _ _ hy hz => simpa only [inner_add_left, add_zero] using hy.add hz
    | smul c y _ hy => simpa only [inner_smul_left, mul_zero] using hy.const_mul (conj c)
  have he (t) : ⟪x, v t⟫_ℂ = ⟪U.starProjection x, v t⟫_ℂ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_left]
    exact U.starProjection_inner_eq_zero x _ (W.le_topologicalClosure (Submodule.subset_span (mem_range_self t)))
  simp_rw [he]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hmem : U.starProjection x ∈ closure (W : Set E) := U.starProjection_apply_mem x
  obtain ⟨y, hy, hyε⟩ := Metric.mem_closure_iff.mp hmem (ε / 2 / (M + 1)) (by positivity)
  rw [dist_eq_norm, lt_div_iff₀ hm] at hyε
  filter_upwards [Metric.tendsto_nhds.mp (hspan y hy) (ε / 2) (by positivity),
    eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  rw [dist_zero_right] at ht ⊢
  have hb := (norm_inner_le_norm (𝕜 := ℂ) (U.starProjection x - y) (v t)).trans_lt
    ((mul_le_mul_of_nonneg_left ((hM t ht₀).trans (by linarith : M ≤ M + 1)) (norm_nonneg _)).trans_lt hyε)
  rw [inner_sub_left] at hb
  exact (norm_le_norm_sub_add _ ⟪y, v t⟫_ℂ).trans_lt (by linarith)

theorem HasDecayingGramRay.positive (h : HasDecayingGramRay v) (x : E) {a : ℂ}
    (he : ∀ t, ⟪x, v t⟫_ℂ = Complex.exp (-(a * (t : ℂ)))) : 0 < a.re := by
  obtain ⟨t, ht, ht₀⟩ := ((Metric.tendsto_nhds.mp (h.weak x) 1 one_pos).and
    (eventually_gt_atTop (0 : ℝ))).exists
  rw [dist_zero_right, he, Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_lt_zero] at ht
  exact pos_of_mul_pos_left ht ht₀.le

theorem HasDecayingGramRay.not_exponential (h : HasDecayingGramRay v)
    (hs : ∀ r t, ⟪v (-r), v (-t)⟫_ℂ = ⟪v t, v r⟫_ℂ) (x : E) (a : ℂ)
    (he : ∀ t, ⟪x, v t⟫_ℂ = Complex.exp (-(a * (t : ℂ)))) : False := by
  have hp := h.positive x he
  have hn := (h.reverse hs).positive x (a := -a) (fun t => by simp [he])
  exact (neg_lt_zero.mpr hp).not_ge hn.le

end Langlands.Global.GeneralLinearResidual
