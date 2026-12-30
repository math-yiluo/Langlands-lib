import Langlands.Endoscopy.Classification.OrderedProjection
import Langlands.Endoscopy.Classification.LocalReferenceImage

/-! # Mixed regular rows of an ordered transfer -/

namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet SimultaneousTransfer
open scoped PointInstances CategoryTheory.MonObj
universe u v w i g r o a b z c d

/-- Read the mixed evaluations on auxiliary regular points. Generation
in a reference chart for the same matching relation then suffices for
the grid span, even if the two charts have different regular indices. -/
def OrderedRegularStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s)
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V} (C : Y.GroupChart m),
    (∀ i j, ∃ (p : Regular V.φ) (c : ℂ), ∀ t,
      Y.grid (OrderedCuts.pair t) i j = c * V.tests.orbital p (C.target t)) →
    Y.DenseRows ∧
      ∀ R : ReferenceChart.{u,v,w,i,g,r,o,a,z,c,d} D x s, R.Generated → Y.GridSpan

end Langlands.Endoscopy.Classification.PacketTable.Transfers
