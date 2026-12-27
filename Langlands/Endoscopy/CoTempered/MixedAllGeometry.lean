import Langlands.Endoscopy.CoTempered.MixedAllCommon
import Langlands.Endoscopy.CoTempered.OrderedCutModels

/-! # Transfer for the mixed comparison from one connected product chart -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllGeometry
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers
open SimultaneousTransfer LocalGroup.OrderedOrbits OrderedCutModels
open scoped Classical
set_option autoImplicit false
universe t v k i g r o a b z

/-- Ordered transfer and Levi comparison results. The first part of
`OrderedCutModelsStatement` supplies `covers`. -/
structure Lemmas : Prop where
  criteria : OrderedCriteria.{t,v,k,i,g,r,o,a}
  signs : OrderedPacketSignsStatement.{t,v,k,i,g,r,o,a}
  orbital : OrderedOrbitalStatement.{g,b}
  matching : Transfer.MatchingStatement.{b}
  group : OrderedMatchingStatement.{t,v,k,i,g,r,o,a,b,z}
  product : OrderedChartStatement.{t,v,k,i,g,r,o,a,b,z}
  covers : ∀ {L P N : LocalGroup.{g}} (O O' : LocalGroup.OrderedOrbits L P N),
    triples O = triples O' → O.Covers O'

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (M : B.Models) {y x : Key K} {s : A (B.P y).I} {q : A (B.P x).I}
    (Y : D.OrderedCuts x q) (Z : D.OrderedCuts y s)

/-- The two sets of weighted triples agree. Only the source needs a chart on
all connected product tests, local solutions and the grid spanning property. -/
structure Charts : Prop where
  common : HEq (triples Y.groupOrbits) (triples Z.groupOrbits)
  target : ∃ (X : SourceSpace F) (V : StableSpace F) (m : LocalMatching X V),
    Nonempty (Y.GroupChart m)
  source : ∃ (X : SourceSpace F) (V : StableSpace F) (m : LocalMatching X V),
    Nonempty (OrderedResidual.ProductChart Z m) ∧ Nonempty (LocalMatching.LocalSolutions.{b,z} m)
  grid : Z.GridSpan
  levi : Z.LeviCharts.{t,v,k,i,g,r,o,a,b,z} F
  radicals : Z.OuterRadicals
  descent : Z.MeasuredDescent
  lifts : ∀ p, ∃ L : Z.TestLifts p, L.Orbital ∧ L.CompactAverages
  relabel : Nonempty (Z.rows.Relabel (D.packetRows y s))
  kinds : D.InnerKinds y s
  ambient : M.Induction y s Z.ambient
  pos : M.Induction (D.choice y s).pos.key 0 Z.pos
  neg : M.Induction (D.choice y s).neg.key 0 Z.neg

end

/-- Transfer smoothness and generation by matched tensors across the common
orbital rows, and derive the ordered inputs at the mixed source. -/
def AllGeometryStatement : Prop :=
  Lemmas.{t,v,k,i,g,r,o,a,b,z} →
  ∀ (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a})
    (M : B.Models) (y x : Key K) (move : A (B.P y).I ≃+ A (B.P x).I),
    (∀ u, B.Presents u) →
    (∀ e : K = none, Nonempty (e ▸ B : PacketTable (W := V) none).OrdinaryCatalog) →
    (B.P x).group = (B.P y).group →
    (∀ s, (B.P x).family.det (move s) = (B.P y).family.det s) →
    (∀ s, (D.choice y s).pos.key.G = (D.choice x (move s)).pos.key.G) →
    (∀ s, (D.choice y s).neg.key.G = (D.choice x (move s)).neg.key.G) →
    (∀ s, ∃ (Y : D.OrderedCuts x (move s)) (Z : D.OrderedCuts y s),
      Charts.{t,v,k,i,g,r,o,a,b,z} F M Y Z) →
    MixedAllCommon.Geometry D M y x move

#check Lemmas
#check Charts
#check AllGeometryStatement
end Langlands.Endoscopy.CoTempered.MixedAllGeometry
