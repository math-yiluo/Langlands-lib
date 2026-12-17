import Langlands.Representation.RealReductive.VoganLoweringHull
import Langlands.Representation.RealReductive.VoganLieBoundSpan
import Langlands.Representation.RealReductive.GradedParabolicLie

/-! # Traces on the zero and positive parts of a simultaneous grading -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.LieWeightProjection LieAlgebra Module Langlands.RealReductive.RealGrading
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {I : Type i}
  {D X : L} {b : Basis I ℂ L} {d f : I → ℝ}

/-- Sum of the second degrees at indices of positive first degree. -/
def positiveGradeTrace [Fintype I] (d f : I → ℝ) : ℝ := ∑ i, if 0 < d i then f i else 0

/-- Restrict an eigenbasis to a selection of real degrees, then transport to
any vector space mapping isomorphically onto the selected part. -/
theorem IsRealAdBasis.part_basis (hd : IsRealAdBasis D b d) (p : ℝ → Prop)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (j : V →ₗ[ℂ] L) (hj : Function.Injective j)
    (hr : LinearMap.range j = ⨆ r : {r // p r}, (ad ℂ L D).eigenspace (r.val : ℂ)) :
    ∃ c : Basis {i // p (d i)} ℂ V, ∀ i, j (c i) = b i.val := by
  let u : {i // p (d i)} → L := fun i => b i.val
  have he : Submodule.span ℂ (Set.range u) = LinearMap.range j := by
    rw [hr]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_iSup_of_mem (⟨d i.val,i.property⟩ : {r // p r})
        (Module.End.mem_eigenspace_iff.mpr (hd i.val))
    · refine iSup_le fun r x hx => ?_
      have hm := mem_eigenSpan_of_ad b (fun a => (d a : ℂ)) D hd (r.val : ℂ)
        (show ⁅D,x⁆ = (r.val : ℂ) • x from Module.End.mem_eigenspace_iff.mp hx)
      apply Submodule.span_mono _ hm
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨⟨i,(Complex.ofReal_injective hi).symm ▸ r.property⟩,rfl⟩
  have hi : LinearIndependent ℂ u := b.linearIndependent.comp _ Subtype.val_injective
  let e := LinearEquiv.ofInjective j hj
  let c := (Basis.span hi).map (LinearEquiv.ofEq _ _ he)
  refine ⟨c.map e.symm,fun i => ?_⟩
  rw [Basis.map_apply]
  change (e (e.symm (c i))).val = _
  rw [e.apply_symm_apply]
  unfold c
  rw [Basis.map_apply,Basis.span_apply]
  rfl

theorem IsRealAdBasis.zero_basis (hd : IsRealAdBasis D b d) (hf : IsRealAdBasis X b f)
    {V : Type v} [LieRing V] [LieAlgebra ℂ V] (j : V →ₗ⁅ℂ⁆ L) (hj : Function.Injective j)
    (hr : LinearMap.range j.toLinearMap = LinearMap.ker (ad ℂ L D)) {Y : V} (hy : j Y = X) :
    ∃ c : Basis {i // d i = 0} ℂ V, IsRealAdBasis Y c (fun i => f i.val) := by
  obtain ⟨c,hc⟩ := hd.part_basis (· = 0) j.toLinearMap hj (by
    rw [hr]
    apply le_antisymm
    · apply le_iSup_of_le (⟨0,rfl⟩ : {r : ℝ // r = 0})
      simp
    · apply iSup_le
      rintro ⟨r,rfl⟩
      simp)
  refine ⟨c,fun i => hj ?_⟩
  have he : j (c i) = b i.val := hc i
  rw [LieHom.map_lie,hy,map_smul,he,hf]

variable [Fintype I]
private theorem sum_selected (p : I → Prop) [DecidablePred p] (a : I → ℝ) :
    ∑ i : {i // p i}, a i.val = ∑ i, if p i then a i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) a).symm

theorem IsRealAdBasis.trace_positive (hd : IsRealAdBasis D b d) (hf : IsRealAdBasis X b f)
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (j : V →ₗ[ℂ] L) (hj : Function.Injective j) (hr : LinearMap.range j = positivePart D)
    (T : Module.End ℂ V) (ht : ∀ y, j (T y) = ⁅X,j y⁆) :
    (LinearMap.trace ℂ V T).re = positiveGradeTrace d f := by
  classical
  obtain ⟨c,hc⟩ := hd.part_basis (0 < ·) j hj hr
  have he (i) : T (c i) = (f i.val : ℂ) • c i := by
    apply hj
    rw [ht,map_smul,hc,hf]
  rw [LinearMap.trace_eq_matrix_trace ℂ c,Matrix.trace,Complex.re_sum,positiveGradeTrace,
    ← sum_selected (fun i => 0 < d i) f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,he,map_smul,Basis.repr_self,
    Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,Complex.ofReal_re]

theorem zero_positive_le (d f : I → ℝ) :
    halfPositiveSum (fun i : {i // d i = 0} => f i.val) + positiveGradeTrace d f / 2 ≤
    halfPositiveSum f := by
  rw [halfPositiveSum,positiveGradeTrace,halfPositiveSum,← add_div,
    sum_selected (fun i => d i = 0) (fun i => max (f i) 0),← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun i _ => ?_
  rcases lt_trichotomy (d i) 0 with h|h|h
  · simp [h.ne,h.not_gt]
  · simp [h]
  · simp [h.ne',h]

theorem zero_positive_eq (hs : ∀ i, 0 ≤ f i * d i) :
    halfPositiveSum (fun i : {i // d i = 0} => f i.val) + positiveGradeTrace d f / 2 =
    halfPositiveSum f := by
  rw [halfPositiveSum,positiveGradeTrace,halfPositiveSum,← add_div,
    sum_selected (fun i => d i = 0) (fun i => max (f i) 0),← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (d i) 0 with h|h|h
  · have hi : f i ≤ 0 := le_of_not_gt fun hi => (mul_neg_of_pos_of_neg hi h).not_ge (hs i)
    simp [h.ne,h.not_gt,hi]
  · simp [h]
  · have hi : 0 ≤ f i := le_of_not_gt fun hi => (mul_neg_of_neg_of_pos hi h).not_ge (hs i)
    simp [h.ne',h,hi]

theorem IsRealAdBasis.half_eq_of_equiv (hd : IsRealAdBasis D b d) (hf : IsRealAdBasis X b f)
    (e : L ≃ₗ⁅ℂ⁆ L) (he : e D = X) : halfPositiveSum f = halfPositiveSum d := by
  have h := hd.map e
  rw [he] at h
  have hs := congrArg Complex.re (hf.sum_eq h fun r => ((max r 0 : ℝ) : ℂ))
  simp only [Complex.re_sum,Complex.ofReal_re] at hs
  rw [halfPositiveSum,halfPositiveSum,hs]
end Langlands.RealReductive.VoganLieResolution
