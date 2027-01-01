import Langlands.Representation.CuspidalInduction.PureSystem.ReadSystem
import Langlands.Representation.CuspidalInduction.ProjectorComparison
import Langlands.Representation.CuspidalInduction.FlatLabel

/-! Reading the ordered averages on a simple class on a lowered plane. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l : List ℝ≥0} (uK : D.InvertibleLevels κ)
  {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
  (smooth : IsSmooth π) {x y : T} {F : Model D b} {E : Model D s}
  (M : Subrepresentation (π.comp (D.K x s).subtype)) (hm : IsAtom M)

include uK hm in
theorem pureAlong_survives (hx : x ∈ E.pts) (P : Factors π) (hk : P.K = D.K x s)
    (hu : P.U.H = E.U ⊓ D.K x s) (hq : P.Q.H = E.Q ⊓ D.K x s) :
    PureAlong E.U E.Q (Piece smooth M) ↔ P.survives M.toSubmodule := by
  let X := Factors.restricted (D.K x s) smooth
  let _ := E.compact
  let _ : IsSemisimpleModule (MonoidAlgebra κ (D.K x s)) (_root_.Representation.asModule (π.comp (D.K x s).subtype)) :=
    SmoothMaschke.isSemisimpleModule (uK x s) X.representation X.isSmooth
  rw [← P.pure_test hk M hm,pureAlong_iff uK E hx (Components.simple_piece X M hm)]
  constructor
  · rintro ⟨N,sn,i⟩
    have sub := (Blocks.atom_iff (X := X) (uK x s)
      (inducedAt_simple (fun z => uK z s) E hx sn) M hm).mpr i
    exact sub.trans ((E.atPt x hx).pure (uK x s) smooth N sn P hk hu hq)
  intro sub
  obtain ⟨N,sn,h⟩ := (E.atPt x hx).identify (uK x s) smooth P hk hu hq M hm sub
  exact ⟨N,sn,(Blocks.atom_iff (X := X) (uK x s)
    (inducedAt_simple (fun z => uK z s) E hx sn) M hm).mp h⟩

include hm in
theorem System.ordered_test (e : System D κ b l) (planes : PlaneFacts D) (hs : s < b)
    (i : (D.grid b l).A.face x y) (hF : F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y))
    (P : Factors π) (hk : P.K = D.K x s) (hu : P.U.H = F.U ⊓ D.K x s)
    (hq : P.Q.H = F.Q ⊓ D.K x s) :
    ((e.incidentSel i hs).keep (Piece smooth M) ∧ PureAlong F.U F.Q (Piece smooth M)) ↔
      (∀ v ∈ M, e.onRestriction uK smooth y v = v) ∧ P.survives M.toSubmodule := by
  obtain ⟨E,d,_⟩ := planes.lower hF hs
  have hx : x ∈ E.pts := d.pts.symm ▸ planes.closed hF i
  have c := e.incident_central smooth uK i hs
  refine and_congr ?_ ?_
  · refine ((e.atPoint y).up_atom_iff smooth (uK y b) M
      (fixed_in_cell D hs i).choose_spec.2.1 c hm).trans ?_
    exact ⟨fun le _ hv => c.fixes (le hv),fun h v hv => ⟨v,h v hv⟩⟩
  rw [← d.pos,← d.neg]
  exact pureAlong_survives uK smooth M hm hx P hk (by rw [d.pos,hu]) (by rw [d.neg,hq])

end CuspidalInduction.LocalCenter
