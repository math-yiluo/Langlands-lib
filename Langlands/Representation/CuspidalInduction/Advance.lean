import Langlands.Representation.CuspidalInduction.GermPath
/-! The remaining local geometric inputs for a nontrivial cut.
The covering and incidence tests are made on the old support. In
particular, no conclusions about the new projections are inputs. -/
noncomputable section
namespace CuspidalInduction.Stage
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {b : ℝ≥0} {l : List ℝ≥0} (F : Stage D π b l)

def Joint (s : ℝ≥0) (first : T → T → T) : Prop :=
  ∀ x z, x ≠ z → ∀ i : F.cut.incident x, ∀ j : F.cut.incident z,
    (∀ p ∈ i.val.1.val, ∀ q ∈ j.val.1.val, D.seg p q ⊆ Function.support F.P) →
    ∃ B : F.cut.ThroughLine s (first x z) i j, B.left.before ∈
      (D.grid b l).C.offers (F.cut.region (F.cut.top B.k.val))

def Passage (s : ℝ≥0) : Prop :=
  ∀ x, 0 < (D.grid s (b :: l)).A.grade x → ∀ i : F.cut.incident x,
    ∃ U Q : Subgroup G, ∃ R : F.cut.SmallerFlat s i U Q,
      R.before ∈ (D.grid b l).C.offers i.val.1.val ∧
      R.afterCut ∈ (D.grid s (b :: l)).C.offers ((D.grid s (b :: l)).A.cell x)

structure StepData : Prop where
  whole : (D.grid b l).A.WholeFaces
  oldMove : F.cut.Movable F.weak (D.grid b l).A (D.grid b l).A b
  newMove : ∀ s, 0 < s → s < b →
    F.cut.Movable F.weak (D.grid b l).A (D.grid s (b :: l)).A s
  joint : ∀ s, s < b → ∃ first,
    FirstGerms (D.grid s (b :: l)).A D.seg first ∧ (∀ x, first x x = x) ∧ F.Joint s first
  passage : ∀ s, s < b → F.Passage s

theorem joined {s : ℝ≥0} {first : T → T → T} (h : F.Joint s first) :
    F.cut.Joined s (D.grid b l).C first := by
  intro x z ne i j hit
  apply h x z ne i j
  intro p hp q hq
  have ep : F.P p = F.cut.R (F.cut.top i.val) := F.cut.constant _ p hp
  have eq : F.P q = F.cut.R (F.cut.top j.val) := F.cut.constant _ q hq
  apply F.consistent.support_segment
  rwa [ep,eq]

theorem refinement {s : ℝ≥0} (h : F.Passage s) {S : Set T}
    (pos : 0 < (D.grid s (b :: l)).A.dim S) :
    F.cut.Refined s (D.grid b l).C (D.grid s (b :: l)).C ((D.grid s (b :: l)).A.top S) := by
  intro c hc x hx i
  obtain ⟨e,dim⟩ := (D.grid s (b :: l)).A.at_top S hc hx
  obtain ⟨U,Q,R,a,k⟩ := h x (pos.trans_eq dim.symm) i
  exact ⟨U,Q,R,a,e ▸ k⟩

variable  [ContinuousConstSMul G T]
    (pos : 0 < F.dim) (data : F.StepData)
attribute [local instance] CutStep.compactK

include pos data in
theorem minimum (hb : 0 < b) : IsLeast F.cut.levels F.cut.first := by
  let _ := isCompact_iff_compactSpace.mp D.closed
  exact F.cut.least_level (F.cut_tops pos) (fun t : D.alcove => t.val)
    continuous_subtype_val D.encounters (F.spread_cut pos) F.indexed F.live hb data.oldMove

def advance (pos : 0 < F.dim) (data : F.StepData) {s : ℝ≥0}
    (member : s ∈ F.cut.levels) : Stage D π s (b :: l) where
  units := F.units
  smooth := F.smooth
  P := F.cut.purified member.1
  live := by rw [F.cut.support_eq];exact member.2
  consistent := by
    obtain ⟨first,cells,same,h⟩ := data.joint s member.1
    exact F.cut.consistent_germs member.1 cells same (F.incidence data.whole member.1)
      (F.cut.lines_of_access member.1 (F.cut.access (F.spread_cut pos) (F.joined h)))
  equiv := F.cut.equiv_new member.1
  finite := F.cut.finite_new member.1 F.finite
  central := F.cut.central_new member.1
  spreads := fun hn => F.cut.new_propagation (F.spread_cut pos) member.1
    (F.refinement (data.passage s member.1) hn)

end CuspidalInduction.Stage
