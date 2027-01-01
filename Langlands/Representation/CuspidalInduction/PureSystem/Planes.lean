import Langlands.Representation.CuspidalInduction.PureSystem.Labels
import Langlands.Representation.CuspidalInduction.Geometry

/-! Incidence and changes of depth on a fixed affine span. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T] (D : Geometry G T)

abbrev Model (r : ℝ≥0) := FlatModel (fun z => D.K z r)

/-- The same plane and radicals at a lower depth, with open inclusion on Levis. -/
structure Lower {b s : ℝ≥0} (F : Model D b) (E : Model D s) : Prop where
  pts : E.pts = F.pts
  pos : E.U = F.U
  neg : E.Q = F.Q
  le : F.L ≤ E.L
  isOpen : IsOpen (F.L.subgroupOf E.L : Set E.L)

/-- Geometry of one offered span, with the original cell retained throughout. -/
structure PlaneFacts : Prop where
  closed : ∀ {b l y F}, F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y) →
    closure ((D.grid b l).A.cell y) ⊆ F.pts
  through : ∀ {b l y F}, F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y) →
    ∀ z ∈ F.pts, ∃ w ∈ F.pts, (D.grid b l).A.face z w ∧
      (D.grid b l).A.grade w = (D.grid b l).A.grade y ∧
      ∃ B ∈ (D.grid b l).C.offers ((D.grid b l).A.cell w), B.U = F.U ∧ B.Q = F.Q
  recut : ∀ {b l y F}, F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y) →
    ∀ {m : List ℝ≥0}, l ⊆ m → ∀ {x}, (D.grid b l).A.face x y →
      ∃ B ∈ (D.grid b m).C.offers ((D.grid b m).A.cell x), Nonempty (Subflat F B)
  lower : ∀ {b l y F}, F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y) →
    ∀ {s}, s < b → ∃ E : Model D s, Lower D F E ∧
      ∀ {x}, (D.grid b l).A.face x y →
        ∃ B ∈ (D.grid s (b :: l)).C.offers ((D.grid s (b :: l)).A.cell x), Nonempty (Subflat E B)

/-- Moving a little into the old cell makes the stabilizer visible. -/
theorem fixed_in_cell {b s : ℝ≥0} {l : List ℝ≥0} {x y : T} (hs : s < b)
    (i : (D.grid b l).A.face x y) :
    ∃ w ∈ (D.grid b l).A.cell y, D.K y b ≤ D.K x s ∧ D.K x s ≤ MulAction.stabilizer G w := by
  obtain ⟨w,hw,hk,fix⟩ := ((mem_closure_iff_frequently.mp i).and_eventually
    (D.across x s b hs)).exists
  exact ⟨w,hw,((D.grid b l).constant y w hw) ▸ hk,fix⟩

end CuspidalInduction.LocalCenter
