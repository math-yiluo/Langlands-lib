import Langlands.Representation.CuspidalInduction.LocalCenter.Action
import Langlands.Representation.CuspidalInduction.PureSystem.Exchange

/-! Read selection of a restricted class on a copy in an arbitrary smooth representation. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {J K : Subgroup G} [CompactSpace J] [CompactSpace K]
  {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
  (smooth : IsSmooth π)

abbrev Piece {K : Subgroup G} (A : Subrepresentation (π.comp K.subtype)) : S κ K :=
  (Factors.restricted K smooth).subrepresentation A

namespace Sel
abbrev onRestriction (e : Sel κ K) (uK : InvertibleProOrder κ K) (smooth : IsSmooth π) :
    Module.End κ V := e.act uK (Factors.restricted K smooth)

variable (e : Sel κ J) (uJ : InvertibleProOrder κ J)
  (M : Subrepresentation (π.comp K.subtype))

theorem on_atom (A : Subrepresentation (π.comp J.subtype)) (ha : IsAtom A) (v : V) (hv : v ∈ A) :
    (e.keep (Piece smooth A) → e.onRestriction uJ smooth v = v) ∧
    (¬e.keep (Piece smooth A) → e.onRestriction uJ smooth v = 0) := by
  let X := Factors.restricted J smooth
  let j := SmoothRep.subtype X A
  exact ⟨fun h => e.act_of_keep uJ h j ⟨v,hv⟩,
    fun h => e.act_of_not_keep uJ (Components.simple_piece X A ha) h j ⟨v,hv⟩⟩

theorem atom_iff (A : Subrepresentation (π.comp J.subtype)) (ha : IsAtom A) :
    e.keep (Piece smooth A) ↔ A.toSubmodule ≤ (e.onRestriction uJ smooth).range := by
  constructor
  · exact fun h v hv => ⟨v,(e.on_atom smooth uJ A ha v hv).1 h⟩
  intro le
  by_contra hn
  apply ha.1
  have c : Central (π.comp J.subtype) (e.onRestriction uJ smooth) := e.central uJ (Factors.restricted J smooth)
  exact bot_unique fun v hv => (Submodule.mem_bot κ).mpr
    ((c.fixes (le hv)).symm.trans ((e.on_atom smooth uJ A ha v hv).2 hn))

omit [CompactSpace K] in
/-- A constituent of the restriction tests the full copy if the old action is central
for the larger group. -/
theorem constituent_iff (le : J ≤ K) (central : Central (π.comp K.subtype) (e.onRestriction uJ smooth))
    (hm : IsAtom M) {Y : S κ J} (sy : Y.IsIrreducible)
    (hit : Appears Y (restr le (Piece smooth M))) :
    e.keep Y ↔ M.toSubmodule ≤ (e.onRestriction uJ smooth).range := by
  obtain ⟨f,v,hv⟩ := hit
  let j : restr le (Piece smooth M) ⟶ Factors.restricted J smooth := ofHom {
    toLinearMap := M.toSubmodule.subtype
    isIntertwining' _ := LinearMap.ext fun _ => rfl }
  have nz : hom (f ≫ j) v ≠ 0 := fun a => hv (Subtype.ext a)
  have hm' : hom (f ≫ j) v ∈ M := (hom f v).property
  constructor
  · intro h
    exact central.full.contains_of_inter hm hm' ⟨_,e.act_of_keep uJ h (f ≫ j) v⟩ nz
  intro sub
  by_contra hn
  exact nz ((central.fixes (sub hm')).symm.trans (e.act_of_not_keep uJ sy hn (f ≫ j) v))

omit [CompactSpace K] in
theorem up_atom_iff [T2Space G] [TotallyDisconnectedSpace G] (le : J ≤ K)
    (central : Central (π.comp K.subtype) (e.onRestriction uJ smooth)) (hm : IsAtom M) :
    (e.up le).keep (Piece smooth M) ↔ M.toSubmodule ≤ (e.onRestriction uJ smooth).range := by
  have sm := Components.simple_piece (Factors.restricted K smooth) M hm
  constructor
  · rintro ⟨_,Y,k,a⟩
    exact (e.constituent_iff smooth uJ M le central hm (e.simple k) a).mp k
  intro sub
  obtain ⟨Y,sy,f,inj⟩ := Blocks.constituent uJ le _ sm
  let _ := Blocks.nontrivial sy
  obtain ⟨v,nz⟩ := exists_ne (0 : Y)
  have a : Appears Y (restr le (Piece smooth M)) := ⟨f,v,fun h => nz (inj (h.trans (map_zero _).symm))⟩
  exact ⟨sm,Y,(e.constituent_iff smooth uJ M le central hm sy a).mpr sub,a⟩

end Sel
end CuspidalInduction.LocalCenter
