import Langlands.Representation.CuspidalInduction.CanonicalCut
import Langlands.Representation.CuspidalInduction.RefinedTop
import Langlands.Representation.CuspidalInduction.StepMap

/-! Transport an entire stage to extra cuts of the current grid. At a
top point the old and refined cells have the same set of flat models.
In particular the propagation condition survives without any new label. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]

structure Grid.Finer {K : T → Subgroup G} (A B : Grid G T K) : Prop where
  strata : A.A.Refined B.A
  offers : ∀ y, B.A.grade y = A.A.grade y →
    A.C.offers (A.A.cell y) = B.C.offers (B.A.cell y)

namespace Stage
variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {b : ℝ≥0} {l m : List ℝ≥0}
    (F : Stage D π b l) (fine : (D.grid b l).Finer (D.grid b m))

def recut : Stage D π b m where
  units := F.units
  smooth := F.smooth
  P := F.P
  live := F.live
  consistent := ⟨F.consistent.idem,
    fun x y h => F.consistent.nest x y (closure_mono (fine.strata.carrier y) h),
    F.consistent.convex⟩
  equiv := F.equiv
  finite := F.finite
  central := F.central
  spreads := by
    intro pos c hc y hy M simple keep
    obtain ⟨top,_,e⟩ := fine.strata.carrier_top F.saturated hc hy
    have dim := fine.strata.dimension F.saturated F.live
    have old := F.spreads (pos.trans_eq dim) _ top y ((D.grid b l).A.inside y) M simple keep
    rw [fine.offers y e,((D.grid b m).A.at_top _ hc hy).1] at old
    exact old

include fine in
theorem dim_recut : (F.recut fine).dim = F.dim :=
  fine.strata.dimension F.saturated F.live

end Stage
end CuspidalInduction
