import Langlands.BaseChange.TwistedCharacter.Socle
import Langlands.Representation.Category.FiniteIndexSemisimplicity

/-! # The socle under restriction to a normal subgroup of finite index -/

noncomputable section

namespace Langlands.Classification

open Representation

universe uG uV

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]

private theorem iSup_atoms_eq_top_of_semisimple (ρ : Representation ℂ G V)
    (hρ : ρ.IsSemisimpleRepresentation) :
    (⨆ S : {S : Subrepresentation ρ // IsAtom S}, S.val) = ⊤ := by
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  have h : e '' {S : Subrepresentation ρ | IsAtom S} =
      {S : Submodule (MonoidAlgebra ℂ G) ρ.asModule | IsAtom S} := by
    ext S
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact (e.isAtom_iff T).mpr hT
    · intro hS
      exact ⟨e.symm S, (e.symm.isAtom_iff S).mpr hS, e.apply_symm_apply S⟩
  calc
    (⨆ S : {S : Subrepresentation ρ // IsAtom S}, S.val) =
        sSup {S : Subrepresentation ρ | IsAtom S} :=
      (sSup_eq_iSup' {S : Subrepresentation ρ | IsAtom S}).symm
    _ = ⊤ := by
      apply e.injective
      rw [e.map_sSup, ← sSup_image, h, sSup_atoms_eq_top, e.map_top]

/-- Every embedding of a semisimple representation has image in the socle. -/
theorem range_le_socle_of_semisimple {W : Type uV} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hσ : σ.IsSemisimpleRepresentation) (j : σ.IntertwiningMap ρ) (hj : Function.Injective j) :
    j.range ≤ socle ρ := by
  rintro _ ⟨w, rfl⟩
  have htop : w ∈ ⨆ S : {S : Subrepresentation σ // IsAtom S}, S.val := by
    rw [iSup_atoms_eq_top_of_semisimple σ hσ]
    exact Submodule.mem_top
  exact Langlands.Subrepresentation.mapsTo_iSup j (fun S : {S : Subrepresentation σ // IsAtom S} =>
    S.val) (socle ρ) (fun S x hx => by
      let i : S.val.toRepresentation.IntertwiningMap σ :=
        ⟨S.val.toSubmodule.subtype, fun _ => rfl⟩
      exact range_le_socle _ (FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom
        S.val S.property) (j.comp i) (hj.comp Subtype.val_injective) ⟨⟨x, hx⟩, rfl⟩) htop

variable (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]

private theorem translate_socle_eq (g : G) :
    FiniteIndexRestriction.translate ρ N g (socle (ρ.comp N.subtype)) =
      socle (ρ.comp N.subtype) := by
  let e := FiniteIndexRestriction.translateOrderIso ρ N g
  rw [Langlands.BaseChange.socle_eq_iSup_atoms]
  change e (⨆ S : {S : Subrepresentation (ρ.comp N.subtype) // IsAtom S}, S.val) = _
  rw [e.map_iSup]
  refine le_antisymm (iSup_le fun S => ?_) (iSup_le fun S => ?_)
  · exact le_iSup_of_le ⟨e S.val, (e.isAtom_iff S.val).mpr S.property⟩ le_rfl
  · exact le_iSup_of_le ⟨e.symm S.val, (e.symm.isAtom_iff S.val).mpr S.property⟩
      (e.apply_symm_apply S.val).ge

/-- The socle of the normal restriction is invariant under the full group. -/
def liftedRestrictionSocle : Subrepresentation ρ where
  toSubmodule := (socle (ρ.comp N.subtype)).toSubmodule
  apply_mem_toSubmodule g v hv := by
    rw [← translate_socle_eq ρ N g] at hv
    exact hv

/-- For a normal subgroup of finite index the two socles agree as subspaces. -/
theorem liftedRestrictionSocle_eq_socle [N.FiniteIndex] :
    liftedRestrictionSocle ρ N = socle ρ := by
  refine le_antisymm ?_ ?_
  · let S := liftedRestrictionSocle ρ N
    have hS : S.toRepresentation.IsSemisimpleRepresentation := by
      apply finiteIndexSemisimplicityAscent ℂ G S.toSubmodule N S.toRepresentation
      apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
      exact Langlands.BaseChange.isSemisimpleModule_socle (ρ.comp N.subtype)
    let j : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
    intro v hv
    exact range_le_socle_of_semisimple hS j Subtype.val_injective ⟨⟨v, hv⟩, rfl⟩
  · intro v hv
    change v ∈ sSup (irreducibleImages ρ) at hv
    refine (sSup_le ?_ : sSup (irreducibleImages ρ) ≤
      (socle (ρ.comp N.subtype)).toSubmodule) hv
    rintro _ ⟨W, hW, hM, π, j, hπ, hj, rfl⟩
    let := hW
    let := hM
    have hπN : Representation.IsSemisimpleRepresentation (π.comp N.subtype) :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
        (FiniteIndexRestriction.isSemisimpleModule_asModule π N hπ)
    let jN : Representation.IntertwiningMap (π.comp N.subtype) (ρ.comp N.subtype) :=
      ⟨j.toLinearMap, fun n => j.isIntertwining' n.val⟩
    exact range_le_socle_of_semisimple hπN jN hj

end Langlands.Classification
