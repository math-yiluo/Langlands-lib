import Langlands.Endoscopy.CoTempered.OrderedResidual
import Langlands.Endoscopy.Classification.OrderedMatching
import Langlands.Endoscopy.Classification.SwapDescent

/-! # Rational matching on connected products and on the ordered cuts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis PacketTable.Transfers
open SimultaneousTransfer LocalGroup.OrderedOrbits
attribute [local instance high] LocalGroup.conjugation
universe u v w i g r o a b z

namespace OrderedResidual
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s)
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {V : StableSpace F}

/-- Compare the embedding with rational matching on the whole connected
product. In the reverse direction only the auxiliary orbital integrands
need representatives on that product. -/
structure ProductChart (m : LocalMatching X V) where
  classes : Y.groupOrbits.Classes m
  points : B.C.kind (B.P x).group = .evenO → ∀ δ j,
    B.S.component (B.P x).group ((Y.groupOrbits.source (classes.row δ)).term j).x =
      (B.P x).family.det s
  source : B.S.Test (B.P x).group → X.tests.Test
  onSource : ∀ f, B.S.Support (B.P x) s f → classes.SourceTest f (source f)
  embedding : ∀ k, Connected D x s k → ∃ v, classes.TargetTest (toKeys D x s k) v ∧
    ∀ f, B.S.Support (B.P x) s f →
      ((D.E x s).transfer.matching _ _ _ (D.E x s).xi f k ↔ Transfer.Matches m.A (source f) v)
  cover : ∀ v, ∃ k, Connected D x s k ∧ classes.TargetTest (toKeys D x s k) v

end OrderedResidual

set_option maxHeartbeats 1600000 in
/-- A single rational chart and local solutions give residual matching and
the tensor comparison on the same cuts. With Levi charts and the geometric
descent and lift formulas they also give the ordered test geometry. -/
def OrderedChartStatement : Prop :=
  OrderedOrbitalStatement.{g,b} → Transfer.MatchingStatement.{b} →
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s)
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V},
    OrderedResidual.ProductChart Y m → Nonempty (LocalMatching.LocalSolutions.{b,z} m) →
    Y.GridSpan → OrderedResidual.Geometry Y ∧ Y.Realizes ∧
    (Y.LeviCharts.{u,v,w,i,g,r,o,a,b,z} F → Y.OuterRadicals → Y.MeasuredDescent →
      (∀ p, ∃ L : Y.TestLifts p, L.Orbital ∧ L.CompactAverages) → Y.TestGeometry)

end Langlands.Endoscopy.CoTempered
