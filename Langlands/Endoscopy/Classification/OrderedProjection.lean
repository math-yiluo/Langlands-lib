import Langlands.Endoscopy.Classification.OrderedMatching
import Langlands.Endoscopy.Classification.OrderedGradedImage
import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram

/-! # The projected image on the original strongly regular rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet SimultaneousTransfer LocalGroup.OrderedOrbits
universe u v w i g r o a b d

/-- Approximation on finite sets of pure tests by a common diagonal row
and scalar, in the topology of pointwise convergence. -/
def OrderedCuts.DenseRows {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s) : Prop :=
  ∀ i j, (fun t => Y.grid (OrderedCuts.pair t) i j) ∈ closure
    {v : (D.E x s).Tests → ℂ | ∃ (δ : Y.groupOrbits.Regular) (c : ℂ),
      v = c • (fun t => Y.grid (OrderedCuts.pair t) δ δ)}

/-- Project the simultaneous transfer image to the given elliptic datum.
Use just its strongly regular transfer rows to compare packet grids. -/
def OrderedProjectionStatement : Prop :=
  OrderedOrbitalStatement.{g,b} → Transfer.MatchingStatement.{b} →
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{b,d} F)
    (laws : DescentLaws.{b}) (e : Z.Ell)
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s) (C : Y.GroupChart (Z.main e)),
    (∀ u, ∃ f, B.S.Support (B.P x) s f ∧ C.classes.SourceTest f u) → Y.DenseRows →
    NonarchimedeanStatement (Z.diagram laws) (Z.rows laws) →
    Layers.GeneratedAt (F := Z.diagram laws) e
      (Set.range (fun t => (Z.Y (Z.top e)).tests.classOf (C.target t))) → Y.GridSpan

end Langlands.Endoscopy.Classification.PacketTable.Transfers
