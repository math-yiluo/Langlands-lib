import Langlands.Representation.CuspidalInduction.LeastSection
import Langlands.Representation.CuspidalInduction.Consequences
import Langlands.Representation.CuspidalInduction.SectionSupport

/-! Realization for a genuine orbit. The point is downstairs. Its full
stabilizer upstairs acts on the actual subspace cut out by the projector. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
universe k u v w t
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {T : Type t} [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) {q : E →* G} {χ : q.ker →* κˣ}
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ E V}

def RealizesAt (χ : q.ker →* κˣ) (π : Representation κ E V) (i : Splittings D q)
    (O : Set (T × Submodule κ V)) : Prop :=
  let := MulAction.compHom T q
  ∃ x : T, let H := MulAction.stabilizer E x
    H = (MulAction.stabilizer G x).comap q ∧
    ∃ (ho : IsOpen (H : Set E)) (W : Subrepresentation (π.comp H.subtype)),
      W.toSubmodule ≠ ⊥ ∧ W.toSubmodule ≤ fixedVectors π (i.2.lift x).range ∧
      FiniteDimensional κ W.toSubmodule ∧ IsSmooth W.toRepresentation ∧
      W.toRepresentation.IsIrreducible ∧
      (∀ z : q.ker, ∃ hz : z.val ∈ H, ∀ w : W.toSubmodule,
        W.toRepresentation ⟨_,hz⟩ w = (χ z : κ) • w) ∧
      Function.Bijective (inducedInclusion π H ho W) ∧
      Function.Bijective (LeftModel.sum H W) ∧ O = orbitOf π x W.toSubmodule

include D in
theorem open_stabilizer (ext : Extension q) (x : T) :
    letI := MulAction.compHom T q
    IsOpen (MulAction.stabilizer E x : Set E) := by
  let := MulAction.compHom T q
  change IsOpen (MulAction.stabilizer E x : Set E)
  rw [show MulAction.stabilizer E x = _ from full_preimage q x]
  exact (D.openStab x).preimage ext.cont

theorem realizes_at [T2Space E] (ext : Extension q) (gen : Genuine χ π)
    (hi : π.IsIrreducible) (adm : IsAdmissible π)
    (i : Splittings D q) {P : T → Module.End κ V}
    (sep : letI := MulAction.compHom T q
           SeparatedFamily π P)
    (nz : ∃ x, P x ≠ 0)
    (fixed : ∀ x, LinearMap.range (P x) ≤ fixedVectors π (i.2.lift x).range) :
    RealizesAt D χ π i (locus P) := by
  let := MulAction.compHom T q
  obtain ⟨x,hx⟩ := nz
  have op : IsOpen (MulAction.stabilizer E x : Set E) := open_stabilizer D ext x
  let s : SeparatedFamily π P := sep
  have fw : (s.fiber x).toSubmodule ≠ ⊥ := mt LinearMap.range_eq_bot.mp hx
  let : FiniteDimensional κ (fixedVectors π (i.2.lift x).range) :=
    adm.2 ⟨_,i.2.open_range ext x (D.isOpen x _)⟩
  refine ⟨x,full_preimage q x,op,s.fiber x,fw,fixed x,
    Submodule.finiteDimensional_of_le (fixed x),smooth_subspace adm.1 _,
    irreducible_of_separation adm.1 hi op _ fw (s.separates x),?_,
    s.fiber_bijective hi hx adm.1 op,s.printed_bijective hi hx adm.1 op,
    s.locus_eq adm.1 hi x hx op⟩
  intro z
  have hz : z.val ∈ MulAction.stabilizer E x := by
    rw [show MulAction.stabilizer E x = _ from full_preimage q x]
    change q z.val ∈ MulAction.stabilizer G x
    rw [show q z.val = 1 from z.property]
    exact Subgroup.one_mem _
  exact ⟨hz,fun w => Subtype.ext (gen.2 z w.val)⟩

end CuspidalInduction.Cover
