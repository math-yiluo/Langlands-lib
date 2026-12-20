import Langlands.Covering.KazhdanPatterson.KPRapidModelTrace

/-! # Rapid Hilbert–Schmidt smoothing and composition -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped ContDiff lp

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

section Columns

variable {ι : Type*} (d : HilbertBasis ι ℂ F)

private def columns (S : F →L[ℂ] F) (h : IsHilbertSchmidt S) : ℓ²(ι, F) :=
  ⟨fun i => S (d i), memℓp_gen (by
    obtain ⟨s,b,hb⟩ := h
    simpa using (hilbertSchmidtBasisIndependence _ _ _ _ S b d).1.mp hb)⟩

omit [CompleteSpace F] in
private theorem norm_columns (S : F →L[ℂ] F) (h : IsHilbertSchmidt S) :
    ‖columns d S h‖ = hilbertSchmidtNormIn d S := by
  have he : ‖columns d S h‖ ^ 2 = ∑' i, ‖(columns d S h) i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (columns d S h)
  exact (Real.sqrt_sq (norm_nonneg (columns d S h))).symm.trans (congrArg Real.sqrt he)

private theorem norm_add_hs (S T : F →L[ℂ] F) (h : IsHilbertSchmidt S) (k : IsHilbertSchmidt T) :
    hilbertSchmidtNormIn d (S + T) ≤ hilbertSchmidtNormIn d S + hilbertSchmidtNormIn d T := by
  rw [← norm_columns d _ h,← norm_columns d _ k,← norm_columns d _ (isHilbertSchmidt_add _ _ h k)]
  exact norm_add_le (columns d S h) (columns d T k)

omit [CompleteSpace F] in
private theorem norm_smul_hs (c : ℂ) (S : F →L[ℂ] F) (h : IsHilbertSchmidt S) :
    hilbertSchmidtNormIn d (c • S) = ‖c‖ * hilbertSchmidtNormIn d S := by
  rw [← norm_columns d _ h,← norm_columns d _ (isHilbertSchmidt_smul _ _ h)]
  exact norm_smul c (columns d S h)

private theorem norm_adjoint_hs (S : F →L[ℂ] F) (h : IsHilbertSchmidt S) :
    hilbertSchmidtNormIn d S.adjoint = hilbertSchmidtNormIn d S := by
  have ht := hilbertSchmidtProductTrace _ _ _ _ S S.adjoint d d h (isHilbertSchmidt_adjoint _ h)
  unfold hilbertSchmidtNormIn
  rw [← traceIn_adjoint_comp_re S.adjoint d,ContinuousLinearMap.adjoint_adjoint,← ht.2.2,
    traceIn_adjoint_comp_re]

end Columns

section Space
variable (E : Type*) [NormedAddCommGroup E]

/-- Operator-norm continuous families with Hilbert–Schmidt norm decaying faster
than every inverse power of the parameter. -/
def kpRapidHilbertSchmidt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℂ (E → H →L[ℂ] H) where
  carrier := {S | Continuous S ∧ ∀ {s : Set H} (d : HilbertBasis s ℂ H) (q : ℕ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, IsHilbertSchmidt (S x) ∧
      hilbertSchmidtNormIn d (S x) ≤ C * (1 + ‖x‖) ^ (-(q : ℝ))}
  zero_mem' := by
    refine ⟨continuous_const, fun d q => ⟨0,le_rfl,fun x => ⟨isHilbertSchmidt_zero,?_⟩⟩⟩
    simp [hilbertSchmidtNormIn]
  add_mem' := by
    rintro S T ⟨hs,h⟩ ⟨ht,k⟩
    refine ⟨hs.add ht, fun d q => ?_⟩
    obtain ⟨c,hc,hS⟩ := h d q
    obtain ⟨e,he,hT⟩ := k d q
    refine ⟨c+e, by positivity, fun x => ⟨isHilbertSchmidt_add _ _ (hS x).1 (hT x).1,?_⟩⟩
    rw [add_mul]
    exact (norm_add_hs d _ _ (hS x).1 (hT x).1).trans (add_le_add (hS x).2 (hT x).2)
  smul_mem' := by
    rintro z S ⟨hs,h⟩
    refine ⟨hs.const_smul z, fun d q => ?_⟩
    obtain ⟨c,hc,hS⟩ := h d q
    refine ⟨‖z‖ * c,by positivity,fun x => ⟨isHilbertSchmidt_smul _ _ (hS x).1,?_⟩⟩
    rw [Pi.smul_apply,norm_smul_hs _ _ _ (hS x).1,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS x).2 (norm_nonneg _)

end Space

variable {E : Type*} [NormedAddCommGroup E]

/-- Compact model kernels furnish rapid Hilbert–Schmidt families. -/
theorem kpRapidHilbertSchmidt_of_model {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} [CompactSpace K] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopologyEither X F] (ν : Measure X) [IsProbabilityMeasure ν]
    (ρ : C(K,ℂ) →L[ℂ] F →L[ℂ] F)
    (hρ : ∀ f : V → ℂ, ∀ hf : ContDiff ℝ ∞ f, (∀ x, x ∉ K → f x = 0) →
      IsHilbertSchmidt (ρ ⟨fun x => f x, hf.continuous.comp continuous_subtype_val⟩))
    (T : SchwartzModelKernel X E K) :
    (⇑(T.operator ρ ν)) ∈ kpRapidHilbertSchmidt E (Lp F 2 ν) :=
  ⟨(T.operator ρ ν).continuous, fun d q => T.rapid ρ ν hρ d q⟩

/-- The two factors may come from unrelated models. No adjoint is needed
in the convolution identity. -/
theorem kpRapidTrace_of_comp {S T : E → F →L[ℂ] F} (hS : S ∈ kpRapidHilbertSchmidt E F)
    (hT : T ∈ kpRapidHilbertSchmidt E F) :
    (fun x => S x ∘L T x) ∈ kpRapidTrace E F := by
  refine ⟨hS.1.clm_comp hT.1, fun q => ?_⟩
  obtain ⟨s,d,_⟩ := exists_hilbertBasis ℂ F
  obtain ⟨c,hc,h⟩ := hS.2 d q
  obtain ⟨e,he,k⟩ := hT.2 d 0
  simp only [Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one] at k
  refine ⟨c * e,by positivity,fun x => ?_⟩
  have hb := HasTracePairingBound.of_hilbertSchmidt d _ _ (h x).1
    (isHilbertSchmidt_adjoint _ (k x).1)
  rw [ContinuousLinearMap.adjoint_adjoint,norm_adjoint_hs _ _ (k x).1] at hb
  refine ⟨hb.1,by positivity,fun A => (hb.2.2 A).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_right_comm c]
  exact mul_le_mul (h x).2 (k x).2 (Real.sqrt_nonneg _) (by positivity)

end Langlands.KazhdanPatterson
