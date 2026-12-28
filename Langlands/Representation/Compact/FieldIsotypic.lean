import Langlands.Representation.Compact.LocallyFiniteIsotypicProjection
import Langlands.Representation.CuspidalSupport.NormalRestrictionCovariance

/-! # Isotypic projectors for semisimple representations over a field -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Compact.SmoothMaschke

open _root_.Representation KFiniteDual.IsotypicProjection
open scoped MonoidAlgebra

variable {k : Type*} [Field k] {P : Type*} [Group P]
  {U T V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup T] [Module k T]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (τ : Representation k P U) (ρ : Representation k P V)

/-- The sum of the images of all intertwiners from `τ`. -/
def isotypic : Subrepresentation ρ :=
  ⨆ f : τ.IntertwiningMap ρ, f.range

theorem toSubmodule_isotypic :
    (isotypic τ ρ).toSubmodule = ⨆ f : τ.IntertwiningMap ρ, f.toLinearMap.range := by
  rw [isotypic, Subrepresentation.toSubmodule_iSup]
  rfl

variable [τ.IsIrreducible]

theorem asSubmodule_isotypic :
    (isotypic τ ρ).asSubmodule = isotypicComponent k[P] ρ.asModule τ.asModule := by
  let e := _root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  change e (⨆ f : τ.IntertwiningMap ρ, f.range) = _
  rw [e.map_iSup, CompactSplitting.isotypicComponent_eq_iSup_range,
    ← (IntertwiningMap.equivLinearMapAsModule τ ρ).surjective.iSup_comp]
  apply iSup_congr
  intro f
  ext v
  rfl

variable [IsSemisimpleModule k[P] ρ.asModule]

/-- Project onto the `τ`-part along all other isotypic components. -/
def projector : ρ.IntertwiningMap ρ :=
  (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm
    (projection k[P] ρ.asModule τ.asModule)

theorem range_projector : (projector τ ρ).range = isotypic τ ρ := by
  apply (_root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).injective
  change ((projector τ ρ).range).asSubmodule = (isotypic τ ρ).asSubmodule
  rw [asSubmodule_isotypic, ← range_projection]
  ext v
  rfl

theorem projector_idempotent : IsIdempotentElem (projector τ ρ).toLinearMap := by
  apply LinearMap.ext
  intro v
  exact congrArg (fun f : Module.End k[P] ρ.asModule =>
    ρ.asModuleEquiv (f (ρ.asModuleEquiv.symm v)))
    (projection_idempotent k[P] ρ.asModule τ.asModule).eq

theorem projector_of_mem {v : V} (hv : v ∈ isotypic τ ρ) : projector τ ρ v = v := by
  rw [← range_projector] at hv
  obtain ⟨w, hw⟩ := hv
  rw [← hw]
  exact LinearMap.congr_fun (projector_idempotent τ ρ).eq w

theorem projector_apply_intertwiner (f : τ.IntertwiningMap ρ) (u : U) :
    projector τ ρ (f u) = f u :=
  projector_of_mem τ ρ ((show f.range ≤ isotypic τ ρ from
    le_iSup (fun g : τ.IntertwiningMap ρ => g.range) f) ⟨u, rfl⟩)

theorem projector_mem_of_mem (S : Subrepresentation ρ) {v : V} (hv : v ∈ S) :
    projector τ ρ v ∈ S :=
  projection_mem_of_mem (S := τ.asModule) S.asSubmodule hv

variable {ρ} {σ : Representation k P W} [IsSemisimpleModule k[P] σ.asModule]

theorem projector_natural (f : ρ.IntertwiningMap σ) (v : V) :
    f (projector τ ρ v) = projector τ σ (f v) :=
  congrArg σ.asModuleEquiv (projection_natural (S := τ.asModule)
    (IntertwiningMap.equivLinearMapAsModule ρ σ f) (ρ.asModuleEquiv.symm v))

variable (δ : Representation k P T) [δ.IsIrreducible]

variable (ρ) in
/-- The projection depends only on the isomorphism class of the simple source. -/
theorem projector_eq_of_equiv (e : τ.Equiv δ) : projector τ ρ = projector δ ρ := by
  let E : τ.asModule ≃ₗ[k[P]] δ.asModule := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule τ δ e.toIntertwiningMap) e.bijective
  have he := E.isotypicComponent_eq (M := ρ.asModule)
  unfold projector projection complement
  congr 2
  rw [he]

/-- A simple representation of another type has zero projector. -/
theorem projector_eq_zero_of_noniso (hne : ¬ Nonempty (τ.Equiv δ)) :
    projector τ δ = 0 := by
  let : IsEmpty (τ.Equiv δ) := not_nonempty_iff.mp hne
  have h : isotypic τ δ ≤ ⊥ := by
    refine iSup_le fun f => ?_
    rw [Subsingleton.elim f 0]
    rintro _ ⟨u, rfl⟩
    exact Submodule.zero_mem _
  rw [← range_projector] at h
  apply IntertwiningMap.ext
  exact LinearMap.ext fun x => (Submodule.mem_bot k).mp (h ⟨x, rfl⟩)

variable (ρ) in
theorem projector_orthogonal (hne : ¬ Nonempty (τ.Equiv δ)) :
    (projector τ ρ).comp (projector δ ρ) = 0 := by
  have h : isotypic δ ρ ≤ (projector τ ρ).ker := by
    refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    change projector τ ρ (f x) = 0
    rw [← projector_natural τ f, projector_eq_zero_of_noniso τ δ hne]
    exact map_zero f
  rw [← range_projector] at h
  apply IntertwiningMap.ext
  exact LinearMap.ext fun x => h ⟨x, rfl⟩

section Decomposition

variable (ρ)

/-- The actual invariant subspace attached to a nonzero isotypic component. -/
def block (c : isotypicComponents k[P] ρ.asModule) : Subrepresentation ρ :=
  (_root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm c.val

/-- Every block is the range of our projector for a simple subrepresentation. -/
theorem block_eq_range (c : isotypicComponents k[P] ρ.asModule) :
    ∃ S : Subrepresentation ρ, ∃ _ : S.toRepresentation.IsIrreducible,
      block ρ c = (projector S.toRepresentation ρ).range := by
  obtain ⟨M, hM, h⟩ := c.property
  let S := (_root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm M
  have hs : S.toRepresentation.IsIrreducible :=
    (NormalRestrictionOrbit.isIrreducible_iff_isSimpleModule S).mpr hM
  refine ⟨S, hs, ?_⟩
  rw [range_projector]
  apply (_root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).injective
  change c.val = (isotypic S.toRepresentation ρ).asSubmodule
  rw [asSubmodule_isotypic, h]
  exact (NormalRestrictionOrbit.subrepresentationAsModuleEquiv S).symm.isotypicComponent_eq

/-- Each vector decomposes uniquely into a finitely supported family of block vectors. -/
theorem isInternal_block [DecidableEq (isotypicComponents k[P] ρ.asModule)] :
    DirectSum.IsInternal (fun c => (block ρ c).toSubmodule) := by
  have h : DirectSum.IsInternal (fun c : isotypicComponents k[P] ρ.asModule => c.val) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents _ _))
      ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents _ _))
  exact h

end Decomposition

omit [IsSemisimpleModule k[P] σ.asModule] in
/-- Equality of equivariant maps can be tested on all simple subrepresentations. -/
theorem intertwiner_ext (f g : ρ.IntertwiningMap σ)
    (h : ∀ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible →
      ∀ v ∈ S, f v = g v) : f = g := by
  have ht : (⊤ : Submodule k[P] ρ.asModule) ≤ (f - g).ker.asSubmodule := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top]
    refine sSup_le fun M hM => ?_
    let S := (_root_.Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm M
    have hs := (NormalRestrictionOrbit.isIrreducible_iff_isSimpleModule S).mpr hM
    intro v hv
    exact sub_eq_zero.mpr (h S hs (ρ.asModuleEquiv v) hv)
  apply IntertwiningMap.ext
  exact LinearMap.ext fun v => sub_eq_zero.mp (ht (Submodule.mem_top (x := ρ.asModuleEquiv.symm v)))

end Langlands.Compact.SmoothMaschke
