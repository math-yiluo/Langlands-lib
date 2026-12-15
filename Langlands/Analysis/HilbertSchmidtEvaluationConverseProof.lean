import Langlands.Analysis.HilbertSchmidtEvaluationConverseStatement
import Langlands.Analysis.HilbertSchmidtCountableBounds

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals

universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X : Type v} [MeasurableSpace X] {μ : Measure X}

omit [CompleteSpace E] in
private theorem evaluation_of_basis {ι : Type u} (b : HilbertBasis ι ℂ E)
    (A : E →L[ℂ] Lp ℂ 2 μ) (k : X → E →L[ℂ] ℂ)
    (h : ∀ i, (A (b i) : X → ℂ) =ᵐ[μ] fun x => k x (b i)) :
    ∀ z : E, (A z : X → ℂ) =ᵐ[μ] fun x => k x z := by
  let S : Submodule ℂ E := {
    carrier := {z | (A z : X → ℂ) =ᵐ[μ] fun x => k x z}
    zero_mem' := by
      simp only [Set.mem_ofPred_eq, map_zero]
      exact Lp.coeFn_zero ℂ 2 μ
    add_mem' := by
      intro z w hz hw
      filter_upwards [hz, hw, Lp.coeFn_add (A z) (A w)] with x hx hy he
      simp only [map_add, he, Pi.add_apply, hx, hy]
    smul_mem' := by
      intro c z hz
      filter_upwards [hz, Lp.coeFn_smul c (A z)] with x hx he
      simp only [map_smul, he, Pi.smul_apply, hx] }
  have hc : IsClosed (S : Set E) := by
    apply isSeqClosed_iff_isClosed.mp
    intro z a hz ha
    obtain ⟨p, hp, he⟩ := (tendstoInMeasure_of_tendsto_Lp
      (A.continuous.continuousAt.tendsto.comp ha)).exists_seq_tendsto_ae
    have hh : ∀ᵐ x ∂μ, ∀ n, A (z (p n)) x = k x (z (p n)) := ae_all_iff.mpr fun n => hz (p n)
    change (A a : X → ℂ) =ᵐ[μ] fun x => k x a
    filter_upwards [he, hh] with x hx hk
    apply tendsto_nhds_unique hx
    exact ((k x).continuous.continuousAt.tendsto.comp (ha.comp hp.tendsto_atTop)).congr
      (fun n => (hk n).symm)
  have hs : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤ S := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [b.dense_span] at hs
  exact fun z => hs (show z ∈ (⊤ : Submodule ℂ E) from trivial)

private theorem integral_basis_norm (f : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)]
  congr 1
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  change _ = Complex.reCLM (∫ x, inner ℂ (f x) (f x) ∂μ)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  congr 1
  funext x
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (f x)

private theorem row_dual {ι : Type u} (b : HilbertBasis ι ℂ E) (f : ι → ℂ)
    (hf : (∑' i, ENNReal.ofReal (‖f i‖ ^ 2)) ≠ ∞) :
    ∃ l : E →L[ℂ] ℂ, (∀ i, l (b i) = f i) ∧
      ‖l‖ ^ 2 = (∑' i, ENNReal.ofReal (‖f i‖ ^ 2)).toReal := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Memℓp (fun i => conj (f i)) 2 := by
    rw [memℓp_gen_iff hp]
    simpa [Real.rpow_two, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hf
  let c : lp (fun _ : ι => ℂ) 2 := ⟨_, hs⟩
  let z := b.repr.symm c
  refine ⟨InnerProductSpace.toDual ℂ E z, fun i => ?_, ?_⟩
  · have hi : ⟪b i, z⟫_ℂ = conj (f i) := by
      rw [← b.repr_apply_apply, show b.repr z = c from b.repr.apply_symm_apply c]
    change ⟪z, b i⟫_ℂ = _
    rw [← inner_conj_symm, hi, starRingEnd_self_apply]
  · rw [(InnerProductSpace.toDual ℂ E).norm_map, show ‖z‖ = ‖c‖ from b.repr.symm.norm_map c,
      ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simpa [Real.rpow_two, c, ENNReal.toReal_ofReal (sq_nonneg _)] using lp.norm_rpow_eq_tsum hp c

/-- Recover evaluations of a Hilbert–Schmidt operator from the images of a Hilbert basis. -/
theorem hilbertSchmidtEvaluationConverse : HilbertSchmidtEvaluationConverseStatement.{u,v} := by
  classical
  intro E _ _ _ X _ μ A hA
  obtain ⟨s, b, h⟩ := hA
  let I := Function.support (fun i => ‖A (b i)‖ ^ 2)
  have : Countable I := Set.countable_coe_iff.mpr h.countable_support
  let f := fun (i : s) (x : X) => if i ∈ I then A (b i) x else 0
  let G := fun x => ∑' i, ENNReal.ofReal (‖f i x‖ ^ 2)
  have hG : G = fun x => ∑' i : I, ENNReal.ofReal (‖A (b i.val) x‖ ^ 2) := by
    funext x
    change (∑' i, ENNReal.ofReal (‖f i x‖ ^ 2)) = _
    rw [tsum_subtype I (fun i => ENNReal.ofReal (‖A (b i) x‖ ^ 2))]
    exact tsum_congr fun i => by by_cases hi : i ∈ I <;> simp [f, hi]
  have hme (i : I) : AEMeasurable (fun x => ENNReal.ofReal (‖A (b i.val) x‖ ^ 2)) μ :=
    ((Lp.aestronglyMeasurable (A (b i.val))).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hm : AEMeasurable G μ := by
    rw [hG]
    exact AEMeasurable.tsum hme
  have hfin : (∫⁻ x, G x ∂μ) ≠ ∞ := by
    rw [hG, lintegral_tsum hme]
    simp_rw [integral_basis_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun i : I => ‖A (b i.val)‖ ^ 2) (fun _ => sq_nonneg _) (h.subtype I)]
    exact ENNReal.ofReal_ne_top
  have hex (x : X) : ∃ l : E →L[ℂ] ℂ, G x ≠ ∞ →
      (∀ i, l (b i) = f i x) ∧ ‖l‖ ^ 2 = (G x).toReal := by
    by_cases hx : G x ≠ ∞
    · obtain ⟨l, hl⟩ := row_dual b (fun i => f i x) hx
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => (hx h').elim⟩
  choose k hk using hex
  refine ⟨k, fun x => (G x).toReal, integrable_toReal_of_lintegral_ne_top hm hfin,
    evaluation_of_basis b A k ?_, (ae_lt_top' hm hfin).mono fun x hx => (hk x hx.ne).2⟩
  intro i
  have hi : (A (b i) : X → ℂ) =ᵐ[μ] f i := by
    by_cases hi : i ∈ I
    · simp [f, hi]
    · have hz : A (b i) = 0 := by simpa [I, Function.mem_support] using hi
      simp only [f, hi, ite_false, hz]
      exact Lp.coeFn_zero ℂ 2 μ
  exact hi.trans ((ae_lt_top' hm hfin).mono fun x hx => ((hk x hx.ne).1 i).symm)

omit [CompleteSpace E] in
/-- Evaluation on a closed subspace, with functionals defined on the ambient space. -/
theorem IsHilbertSchmidt.evaluationOn {W : Submodule ℂ E} [CompleteSpace W]
    {A : E →L[ℂ] Lp ℂ 2 μ} (h : IsHilbertSchmidt (A ∘L W.subtypeL)) :
    ∃ (k : X → E →L[ℂ] ℂ) (g : X → ℝ), Integrable g μ ∧
      (∀ z ∈ W, (A z : X → ℂ) =ᵐ[μ] fun x => k x z) ∧
      (∀ᵐ x ∂μ, ‖k x‖ ^ 2 ≤ g x) := by
  obtain ⟨k, g, hg, he, hk⟩ := hilbertSchmidtEvaluationConverse W X μ _ h
  let P := W.orthogonalProjectionOnto
  refine ⟨fun x => k x ∘L P, fun x => g x * ‖P‖ ^ 2, hg.mul_const _, ?_, ?_⟩
  · intro z hz
    have hp : P z = ⟨z, hz⟩ := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hz⟩
    simp only [ContinuousLinearMap.comp_apply, hp]
    exact he ⟨z, hz⟩
  · filter_upwards [hk] with x hx
    rw [← hx, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((k x).opNorm_comp_le P) 2

end Langlands.Analysis.OperatorIdeals
