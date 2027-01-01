import Langlands.Representation.CuspidalInduction.PureSystem.ReadSystem
import Langlands.Representation.CuspidalInduction.PureSystem.LiftLabel
import Langlands.Representation.CuspidalInduction.PureSystem.LeviChange
import Langlands.Representation.CuspidalInduction.PureSystem.Propagation

/-! Selection of Levi classes before and after changing depth. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l : List ℝ≥0} (uK : D.InvertibleLevels κ)
  {F : Model D b} {E : Model D s} (d : Lower D F E)
  {x y : T} {N : S κ E.L} {Y : S κ F.L} {e : System D κ b l}

/-- Pull a selection back to the simple inducing labels at a point of a plane. -/
def along (F : Model D b) {y : T} (hy : y ∈ F.pts) (a : Sel κ (D.K y b)) : Sel κ F.L where
  keep Y := Y.IsIrreducible ∧ a.keep (inducedAt (fun z => uK z b) F y hy Y)
  simple h := h.1
  iso i h := ⟨isIrreducible_of_iso i h.1, a.iso ((ind (F.atPt y hy).D (uK y b)).mapIso i) h.2⟩

theorem Lower.induced_iff (hs : s < b) (hx : x ∈ E.pts) (hy : y ∈ F.pts)
    (i : (D.grid b l).A.face x y) (sn : N.IsIrreducible) (sy : Y.IsIrreducible)
    (a : Appears Y (restr d.le N)) :
    (e.incidentSel i hs).keep (inducedAt (fun z => uK z s) E x hx N) ↔
    (e.atPoint y).keep (inducedAt (fun z => uK z b) F y hy Y) :=
  e.incident_iff uK i hs (inducedAt_simple _ E hx sn) (inducedAt_simple _ F hy sy)
    (d.appears uK hx hy _ sy a)

theorem Lower.along_up (hs : s < b) (hx : x ∈ E.pts) (hy : y ∈ F.pts)
    (i : (D.grid b l).A.face x y) :
    along uK E hx (e.incidentSel i hs) = (along uK F hy (e.atPoint y)).up d.le := by
  apply Sel.ext
  intro N
  constructor
  · rintro ⟨sn,k⟩
    obtain ⟨Y,sy,a⟩ := d.constituent uK hy sn
    exact ⟨sn,Y,⟨sy,(d.induced_iff uK hs hx hy i sn sy a).mp k⟩,a⟩
  rintro ⟨sn,Y,⟨sy,k⟩,a⟩
  exact ⟨sn,(d.induced_iff uK hs hx hy i sn sy a).mpr k⟩

variable {uK} {n : ℕ}

include d in
theorem System.PurePropagation.across (p : e.PurePropagation uK) (planes : PlaneFacts D)
    (hs : s < b) (hn : 0 < n) (g : (D.grid b l).A.grade y = n)
    (hF : F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y))
    (i : (D.grid b l).A.face x y) (hx : x ∈ E.pts) (sn : N.IsIrreducible)
    (k : (e.incidentSel i hs).keep (inducedAt (fun z => uK z s) E x hx N)) :
    ∀ z (hz : z ∈ E.pts), (e.pureAt hs n z).keep (inducedAt (fun w => uK w s) E z hz N) := by
  have hy := (D.grid b l).C.contains _ _ hF ((D.grid b l).A.inside y)
  have label : (along uK E hx (e.incidentSel i hs)).keep N := ⟨sn,k⟩
  rw [d.along_up uK hs hx hy i] at label
  obtain ⟨_,Y,⟨sy,ky⟩,a⟩ := label
  have all := p.on_plane (g.symm ▸ hn) hF hy sy ky
  intro z hz
  obtain ⟨w,hw,j,gw,B,hB,pos,neg⟩ := planes.through hF z (d.pts ▸ hz)
  exact d.enters uK hs hz hw j (gw.trans g) hB pos neg sn sy a (all w hw)

/-- Propagation of the new selections on the refined grid, before bundling a system. -/
theorem System.PurePropagation.pureAt_family (p : e.PurePropagation uK) (planes : PlaneFacts D)
    (hs : s < b) (hn : 0 < n) (x : T) (M : S κ (D.K x s)) (k : (e.pureAt hs n x).keep M) :
    ∃ B ∈ (D.grid s (b :: l)).C.offers ((D.grid s (b :: l)).A.cell x),
      HasFamily (fun z => uK z s) B (fun z => (e.pureAt hs n z).keep) x M := by
  obtain ⟨y,g,i,ky,F,hF,pure⟩ := k
  obtain ⟨E,d,sub⟩ := planes.lower hF hs
  have hx : x ∈ E.pts := d.pts.symm ▸ planes.closed hF i
  rw [← d.pos,← d.neg] at pure
  obtain ⟨N,sn,⟨j⟩⟩ := (pureAlong_iff uK E hx ((e.incidentSel i hs).simple ky)).mp pure
  obtain ⟨B,hB,⟨I⟩⟩ := sub i
  have bx := (D.grid s (b :: l)).C.contains _ _ hB ((D.grid s (b :: l)).A.inside x)
  refine ⟨B,hB,family_subflat (fun z => uK z s) E I bx (fun z => (e.pureAt hs n z).iso)
    ⟨hx,N,sn,⟨j⟩,?_⟩⟩
  exact p.across d planes hs hn g hF i hx sn ((e.incidentSel i hs).iso j.symm ky)

/-- At the level of classes every old supported cell of the designated grade
contributes its whole closure. -/
theorem System.PurePropagation.support_pureAt (p : e.PurePropagation uK) (planes : PlaneFacts D)
    (hs : s < b) (hn : 0 < n) : {x | ∃ M, (e.pureAt hs n x).keep M} = e.oldStar n := by
  apply Set.Subset.antisymm (e.support_pureAt_le hs n)
  rintro x ⟨y,⟨M,k⟩,g,i⟩
  obtain ⟨F,hF,hy,Y,sy,_,all⟩ := p y (g.symm ▸ hn) M k
  obtain ⟨E,d,_⟩ := planes.lower hF hs
  have hx : x ∈ E.pts := d.pts.symm ▸ planes.closed hF i
  let _ := E.compact
  obtain ⟨N,sn,a⟩ := lift_label d.le d.isOpen ((E.atPt x hx).levi_units (uK x s)) sy
  exact ⟨_,d.enters uK hs hx hy i g hF rfl rfl sn sy a (all y hy)⟩

end CuspidalInduction.LocalCenter
