import Langlands.AllFieldBZ.Representation.CuspidalSupport.ConstituentProof
import Langlands.AllField.Representation.CuspidalSupport.CuspidalityComparisonProof
import Langlands.Group.GL.OneBlockShape
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof

/-! # Supercuspidal subquotients on the first factor of a product Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi

open GeneralLinear WeylBranchPieces

universe u v

section Slice

variable {A H : Type u} [Group A] [Group H] [TopologicalSpace A] [TopologicalSpace H]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (W : Representation ℂ (A × H) V)

/-- The restriction to the first factor on vectors fixed by an open subgroup of the second. -/
def slice (K : OpenSubgroup H) : Subrepresentation (W.comp (MonoidHom.inl A H)) where
  toSubmodule := fixedVectors (W.comp (MonoidHom.inr A H)) K.toSubgroup
  apply_mem_toSubmodule a v hv := by
    change ∀ h : K, W (1, h.val) v = v at hv
    change ∀ h : K, W (1, h.val) (W (a, 1) v) = W (a, 1) v
    intro h
    have hc : ((1, h.val) : A × H) * (a, 1) = (a, 1) * (1, h.val) := by simp
    rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, hv h]

theorem slice_admissible (hW : IsAdmissible W) (K : OpenSubgroup H) :
    IsAdmissible (slice W K).toRepresentation := by
  constructor
  · intro v
    obtain ⟨O, hO⟩ := hW.1 v.1
    refine ⟨O.comap (MonoidHom.inl A H) (continuous_id.prodMk continuous_const), ?_⟩
    intro k
    exact Subtype.ext (hO ⟨_, OpenSubgroup.mem_comap.mp k.2⟩)
  intro L
  let O : OpenSubgroup (A × H) := L.comap (MonoidHom.fst A H) continuous_fst ⊓
    K.comap (MonoidHom.snd A H) continuous_snd
  have hfin := hW.2 O
  let f : fixedVectors (slice W K).toRepresentation L.toSubgroup →ₗ[ℂ]
      fixedVectors W O.toSubgroup :=
    { toFun := fun v => ⟨v.1.1, by
        change ∀ g : O, W g v.1.1 = v.1.1
        intro g
        have h0 : W (g.val.1, 1) v.1.1 = v.1.1 := congrArg Subtype.val (v.2 ⟨_, g.2.1⟩)
        have h1 : W (1, g.val.2) v.1.1 = v.1.1 := v.1.2 ⟨_, g.2.2⟩
        have hg : (g.val.1, (1 : H)) * (1, g.val.2) = g.val := by simp
        exact (congrArg (fun x => W x v.1.1) hg.symm).trans (by
          rw [map_mul, Module.End.mul_apply, h1, h0])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f fun v w h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : fixedVectors W O.toSubgroup => (x : V)) h))

/-- A single lift of a nonzero vector suffices to find an admissible slice. -/
theorem exists_slice (hW : IsSmooth W) {X : Type v} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ A X) (hi : ρ.IsIrreducible)
    (hs : IsSubquotient (W.comp (MonoidHom.inl A H)) ρ) :
    ∃ K, IsSubquotient (slice W K).toRepresentation ρ := by
  obtain ⟨S, q, hq⟩ := hs
  have : IsSimpleModule (MonoidAlgebra ℂ A) ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hi
  have : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) ρ.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨v, hv⟩ := hq x
  obtain ⟨O, hO⟩ := hW v.1
  let K := O.comap (MonoidHom.inr A H) (continuous_const.prodMk continuous_id)
  have hfix : v.1 ∈ (slice W K).toSubmodule := fun k => hO ⟨_, k.2⟩
  let R : Subrepresentation (slice W K).toRepresentation :=
    { toSubmodule := S.toSubmodule.comap (slice W K).toSubmodule.subtype
      apply_mem_toSubmodule := fun a _ h => S.apply_mem_toSubmodule a h }
  let j : R.toSubmodule →ₗ[ℂ] S.toSubmodule :=
    LinearMap.codRestrict S.toSubmodule ((slice W K).toSubmodule.subtype ∘ₗ R.toSubmodule.subtype)
      (fun v => v.2)
  let p : R.toRepresentation.IntertwiningMap ρ :=
    { toLinearMap := q.toLinearMap ∘ₗ j
      isIntertwining' := fun a => by
        ext w
        exact LinearMap.congr_fun (q.isIntertwining' a) (j w) }
  refine ⟨K, R, p, (Representation.IsIrreducible.surjective_or_eq_zero p).resolve_right ?_⟩
  intro h
  apply hx
  rw [← hv]
  exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h)
    (⟨⟨v.1, hfix⟩, v.2⟩ : R.toSubmodule)

end Slice

variable {E : Type u} [Field E] (T : LocalFieldData E) {n : ℕ}

/-- A supercuspidal constituent of an admissible general linear representation embeds in it. -/
theorem cuspidal_embedding (hn : 0 < n) {V X : Type v}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (W : Representation ℂ (GeneralLinear n E) V) (ρ : Representation ℂ (GeneralLinear n E) X) :
    letI := T.topology
    IsAdmissible W → ρ.IsIrreducible → IsSupercuspidal ρ → IsSubquotient W ρ →
    ∃ f : ρ.IntertwiningMap W, Function.Injective f := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let B := CuspidalSupport.LeviAdmissibility.oneBlock n hn
  let e := B.singleBlockLeviEquivContinuous rfl E
  intro hW hi hc hs
  let A := SmoothRep.pullback e (SmoothRep.of W hW.1)
  let D := SmoothRep.pullback e (SmoothRep.of ρ hc.1.1)
  have hA : A.IsAdmissible := isAdmissible_comp_continuousMulEquiv W e hW
  have hD : D.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff ρ e).mpr hi
  have hDc : CuspidalSupport.IsLeviCuspidal B D.representation :=
    (AllField.CuspidalSupport.singleBlockCuspidalityClause T n B rfl X ρ).mpr hc
  have hsub : SmoothRep.IsSubquotient D A :=
    SmoothRep.isSubquotient_iff_representation.mpr (hs.comp e.toMonoidHom)
  obtain ⟨i, hi'⟩ := (AllFieldBZ.CuspidalSupport.leviCuspidalConstituentTheorem
    (AllFieldBZ.LocalFieldPackage.ofField E) T B A D hA hD hDc hsub).1
  let f := SmoothRep.hom i
  refine ⟨{ toLinearMap := f.toLinearMap, isIntertwining' := ?_ }, hi'⟩
  intro g
  obtain ⟨g, rfl⟩ := e.surjective g
  exact f.isIntertwining' g

/-- Supercuspidal occurrence on the first factor of an admissible product lifts to a
first-factor embedding. The restriction itself need not be admissible. -/
theorem cuspidal_embedding_prod (hn : 0 < n) {H : Type u} [Group H] [TopologicalSpace H]
    {V X : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (W : Representation ℂ (GeneralLinear n E × H) V) (ρ : Representation ℂ (GeneralLinear n E) X) :
    letI := T.topology
    IsAdmissible W → ρ.IsIrreducible → IsSupercuspidal ρ →
    IsSubquotient (W.comp (MonoidHom.inl _ H)) ρ →
    ∃ f : ρ.IntertwiningMap (W.comp (MonoidHom.inl _ H)), Function.Injective f := by
  let := T.topology
  intro hW hi hc hs
  obtain ⟨K, hK⟩ := exists_slice W hW.1 ρ hi hs
  obtain ⟨i, hi'⟩ := cuspidal_embedding T hn _ ρ (slice_admissible W hW K) hi hc hK
  exact ⟨(subtypeMap (slice W K)).comp i, Subtype.val_injective.comp hi'⟩

end Langlands.Endoscopy.CoTempered.AubertLevi
