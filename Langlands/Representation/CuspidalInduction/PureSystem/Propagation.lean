import Langlands.Representation.CuspidalInduction.LocalCenter.System
import Langlands.Representation.CuspidalInduction.PureSystem.Exchange
import Langlands.Representation.CuspidalInduction.PureSystem.Planes

/-! Propagation for selections of simple classes on all positive-dimensional cells. -/
noncomputable section
namespace CuspidalInduction.LocalCenter.System
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b : ℝ≥0} {l m : List ℝ≥0} (e : System D κ b l)

/-- Regard the same selections as a system on a subdivision. -/
def subdivide (fine : (D.grid b l).A.Refined (D.grid b m).A) : System D κ b m where
  atPoint := e.atPoint
  equiv := e.equiv
  face := fun {_ y} h => e.face (closure_mono (fine.carrier y) h)
  finite := e.finite

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  (uK : D.InvertibleLevels κ)

/-- At each selected class one can choose a plane and a single simple Levi label. -/
def PurePropagation : Prop :=
  ∀ x, 0 < (D.grid b l).A.grade x → ∀ M, (e.atPoint x).keep M →
    ∃ F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell x),
      HasFamily (fun z => uK z b) F (fun z => (e.atPoint z).keep) x M

theorem initial_propagation
    (triv : ∀ x M, (e.atPoint x).keep M ↔ M.IsIrreducible ∧ Blocks.Constant M) :
    e.PurePropagation uK := by
  intro x pos M hm
  obtain ⟨F,hF⟩ := (D.grid b l).cover x pos
  have hx := (D.grid b l).C.contains _ _ hF ((D.grid b l).A.inside x)
  obtain ⟨sm,ct⟩ := (triv x M).mp hm
  obtain ⟨_,Y,sy,i,all⟩ := constant_family (fun z => uK z b) F hx sm ct
  exact ⟨F,hF,hx,Y,sy,i,fun z hz => (triv z _).mpr (all z hz)⟩

variable {e uK}

/-- Any offered plane on which a selected class is induced propagates that label. -/
theorem PurePropagation.on_plane (p : e.PurePropagation uK)
    {x : T} (pos : 0 < (D.grid b l).A.grade x) {F : Model D b}
    (hF : F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell x)) (hx : x ∈ F.pts)
    {Y : S κ F.L} (sy : Y.IsIrreducible)
    (sel : (e.atPoint x).keep (inducedAt (fun z => uK z b) F x hx Y)) :
    ∀ z (hz : z ∈ F.pts), (e.atPoint z).keep (inducedAt (fun w => uK w b) F z hz Y) := by
  obtain ⟨B,hB,hx',N,sn,⟨i⟩,all⟩ := p x pos _ sel
  obtain ⟨R⟩ := (D.grid b l).C.align _ F hF B hB x ((D.grid b l).A.inside x)
  intro z hz
  obtain ⟨f,hf⟩ := exchange_classes (fun z => uK z b) (fun z => D.isOpen z b)
    (fun g z => D.conj g z b) R hx hx' sy sn i.symm z hz
  have c : Conj (D.conj R.g z b) (inducedAt (fun w => uK w b) F z hz Y)
      (inducedAt (fun w => uK w b) B _ (R.maps z hz) N) f := hf
  exact (e.equiv R.g z c).mpr (all _ (R.maps z hz))

theorem PurePropagation.subdivide (p : e.PurePropagation uK)
    (planes : PlaneFacts D) (sub : l ⊆ m) (fine : (D.grid b l).A.Refined (D.grid b m).A) :
    (e.subdivide fine).PurePropagation uK := by
  intro x pos M hm
  obtain ⟨F,hF,label⟩ := p x (pos.trans_le (fine.le x)) M hm
  obtain ⟨B,hB,⟨I⟩⟩ := planes.recut hF sub (subset_closure ((D.grid b l).A.inside x))
  have hx := (D.grid b m).C.contains _ _ hB ((D.grid b m).A.inside x)
  exact ⟨B,hB,family_subflat (fun z => uK z b) F I hx
    (fun z => (e.atPoint z).iso) label⟩

end CuspidalInduction.LocalCenter.System
