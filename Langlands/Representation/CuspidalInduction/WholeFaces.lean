import Langlands.Representation.CuspidalInduction.CanonicalCut
/-! Constancy of the incident star after refinement. The upper and
lower face tests are applied to the two nested subdivisions. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w

def Strata.WholeFaces {T : Type v} [TopologicalSpace T] (A : Strata T) : Prop :=
  ∀ x y, x ∈ closure (A.cell y) → A.cell x ⊆ closure (A.cell y)

namespace Stage
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {b : ℝ≥0} {l : List ℝ≥0} (F : Stage D π b l)

theorem star (whole : (D.grid b l).A.WholeFaces) {x t : T}
    (h : t ∈ (D.grid b l).A.cell x) : F.cut.incident t = F.cut.incident x := by
  ext i
  let c := i.1
  change t ∈ closure c.val ↔ x ∈ closure c.val
  rw [← (F.base_spec c).2.2]
  constructor
  · exact fun ht => whole _ _ ht (by rw [(D.grid b l).A.same h];exact (D.grid b l).A.inside _)
  exact fun hx => whole _ _ hx h

theorem incidence (whole : (D.grid b l).A.WholeFaces) {s : ℝ≥0} (hs : s < b)
    (x y : T) (inc : (D.grid s (b :: l)).A.face x y) :
    F.cut.LiesOver s x y :=
  ⟨_,inc,fun t ht => ⟨(D.grid s (b :: l)).constant y t ht,
    F.star whole ((D.refines b l s hs).carrier y ht)⟩⟩

end Stage
end CuspidalInduction
