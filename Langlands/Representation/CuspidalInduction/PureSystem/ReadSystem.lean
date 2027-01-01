import Langlands.Representation.CuspidalInduction.PureSystem.ReadAtoms
import Langlands.Representation.CuspidalInduction.PureSystem.Criterion
import Langlands.Representation.CuspidalInduction.Purify
import Langlands.Representation.CuspidalInduction.Subfactors

/-! Reading old face relations on smooth objects and their simple summands. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open Filter Topology
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l : List ℝ≥0}

/-- Across an old face, the coface group fixes the face point. -/
theorem fixes_face (D : Geometry G T) {x y : T} (i : (D.grid b l).A.face x y) :
    D.K y b ≤ MulAction.stabilizer G x := by
  have ht : Tendsto (fun t : T => (t,b)) (𝓝 x) (𝓝 (x,b)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  obtain ⟨w,hw,_,fix⟩ := ((mem_closure_iff_frequently.mp i).and_eventually
    (ht.eventually (D.nearby (x,b)))).exists
  exact ((D.grid b l).constant y w hw) ▸ fix

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
  (smooth : IsSmooth π)

namespace System
variable (e : System D κ b l) (uK : D.InvertibleLevels κ)

abbrev onRestriction (uK : D.InvertibleLevels κ) (smooth : IsSmooth π) (x : T) :
    Module.End κ V := (e.atPoint x).onRestriction (uK x b) smooth

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem onRestriction_central (x : T) : Central (π.comp (D.K x b).subtype) (e.onRestriction uK smooth x) :=
  (e.atPoint x).central (uK x b) (Factors.restricted _ smooth)

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem equivariant : Equivariant π (e.onRestriction uK smooth) := by
  intro g x v
  let X := Factors.restricted (D.K x b) smooth
  let W := LinearMap.eqLocus ((e.onRestriction uK smooth (g • x)).comp (π g))
    ((π g).comp (e.onRestriction uK smooth x))
  have sub : (sSup {M : Subrepresentation X.representation | IsAtom M}).toSubmodule ≤ W := by
    rw [Langlands.Subrepresentation.toSubmodule_sSup]
    refine iSup₂_le fun M hm v hv => ?_
    let t := conjugate_action (π := π) g (D.conj g x b)
    obtain ⟨f,hf⟩ := copies_conjugate (D.conj g x b) (SmoothRep.of π smooth) M
      (Iso.refl _) (Iso.refl _)
    have c : Conj (D.conj g x b) (Piece smooth M) (Piece smooth (t.shift M)) f := hf
    have a := (e.atPoint x).on_atom smooth (uK x b) M hm v hv
    have d := (e.atPoint (g • x)).on_atom smooth (uK _ b) (t.shift M) (t.atom hm) (π g v)
      ⟨v,hv,rfl⟩
    change (e.atPoint (g • x)).onRestriction (uK _ b) smooth (π g v) =
      π g ((e.atPoint x).onRestriction (uK _ b) smooth v)
    by_cases k : (e.atPoint x).keep (Piece smooth M)
    · rw [a.1 k,d.1 ((e.equiv g x c).mp k)]
    rw [a.2 k,d.2 (mt (e.equiv g x c).mpr k),map_zero]
  rw [Components.span_atoms X (uK x b)] at sub
  exact sub (show v ∈ (⊤ : Subrepresentation X.representation) from Submodule.mem_top)

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem face_central {x y : T} (i : (D.grid b l).A.face x y) :
    Central (π.comp (D.K y b).subtype) (e.onRestriction uK smooth x) := by
  apply Central.enlarge (D.nested b l i) (e.onRestriction_central smooth uK x)
  intro g v
  have h := e.equivariant smooth uK g.val x v
  rw [MulAction.mem_stabilizer_iff.mp (fixes_face D i g.property)] at h
  exact h

theorem face_range {x y : T} (i : (D.grid b l).A.face x y) :
    (e.onRestriction uK smooth y).range ≤ (e.onRestriction uK smooth x).range := by
  let K := D.K y b
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule (uK y b) _ (Factors.restricted K smooth).isSmooth
  apply atom_test (e.onRestriction_central smooth uK y).sub
  intro M hm le
  apply ((e.atPoint x).up_atom_iff smooth (uK x b) M (D.nested b l i)
    (e.face_central smooth uK i) hm).mp
  exact e.face i (((e.atPoint y).atom_iff smooth (uK y b) M hm).mpr le)

theorem onRestriction_constant {x y : T} (h : y ∈ (D.grid b l).A.cell x) :
    e.onRestriction uK smooth y = e.onRestriction uK smooth x := by
  have k : x ∈ (D.grid b l).A.cell y := by
    rw [(D.grid b l).A.same h]
    exact (D.grid b l).A.inside _
  exact (e.onRestriction_central smooth uK y).unique (e.face_central smooth uK (subset_closure k))
    (le_antisymm (e.face_range smooth uK (subset_closure k))
      (e.face_range smooth uK (subset_closure h)))

theorem incident_central {x y : T} (i : (D.grid b l).A.face x y) (hs : s < b) :
    Central (π.comp (D.K x s).subtype) (e.onRestriction uK smooth y) :=
  central_at_incident (e.equivariant smooth uK) _ (e.onRestriction_central smooth uK) i
    (fun _ h => e.onRestriction_constant smooth uK h) (D.across x s b hs)

include uK in
/-- Every simple constituent gives the same answer to the old selection test. -/
theorem incident_iff {x y : T} (i : (D.grid b l).A.face x y) (hs : s < b)
    {M : S κ (D.K x s)} {Y : S κ (D.K y b)} (sm : M.IsIrreducible) (sy : Y.IsIrreducible)
    (a : Appears Y (restr (fixed_in_cell D hs i).choose_spec.2.1 M)) :
    (e.incidentSel i hs).keep M ↔ (e.atPoint y).keep Y := by
  obtain ⟨X,⟨A,ha,⟨j⟩⟩,_⟩ := simultaneous_copies (uK x s) (uK x s) (D.isOpen x s)
    (D.isOpen x s) sm sm
  have le := (fixed_in_cell D hs i).choose_spec.2.1
  have c := e.incident_central X.isSmooth uK i hs
  refine Iff.trans ⟨(e.incidentSel i hs).iso j,(e.incidentSel i hs).iso j.symm⟩ ?_
  refine ((e.atPoint y).up_atom_iff X.isSmooth (uK y b) A le c ha).trans
    ((e.atPoint y).constituent_iff X.isSmooth (uK y b) A le c ha sy ?_).symm
  obtain ⟨f,v,nz⟩ := a
  let k : restr le M ⟶ restr le (Piece X.isSmooth A) := ofHom {
    toLinearMap := (hom j.hom).toLinearMap
    isIntertwining' g := (hom j.hom).isIntertwining' (Subgroup.inclusion le g) }
  exact ⟨f ≫ k,v,(map_ne_zero_iff (equivOfIso j).toLinearEquiv
    (equivOfIso j).toLinearEquiv.injective).mpr nz⟩

include uK in
theorem incident_all {x y : T} (i : (D.grid b l).A.face x y) (hs : s < b)
    {M : S κ (D.K x s)} (sm : M.IsIrreducible) :
    (e.incidentSel i hs).keep M ↔ ∀ Y : S κ (D.K y b), Y.IsIrreducible →
      Appears Y (restr (fixed_in_cell D hs i).choose_spec.2.1 M) → (e.atPoint y).keep Y := by
  constructor
  · exact fun k _ sy a => (e.incident_iff uK i hs sm sy a).mp k
  intro h
  obtain ⟨Y,sy,f,inj⟩ := Blocks.constituent (uK y b) (fixed_in_cell D hs i).choose_spec.2.1 _ sm
  let _ := Blocks.nontrivial sy
  obtain ⟨v,nz⟩ := exists_ne (0 : Y)
  have a : Appears Y (restr (fixed_in_cell D hs i).choose_spec.2.1 M) :=
    ⟨f,v,fun t => nz (inj (t.trans (map_zero _).symm))⟩
  exact (e.incident_iff uK i hs sm sy a).mpr (h Y sy a)

end System
end CuspidalInduction.LocalCenter
