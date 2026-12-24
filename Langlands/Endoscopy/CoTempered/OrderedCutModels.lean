import Langlands.Endoscopy.Classification.OrderedConnected
import Langlands.Endoscopy.Classification.SwapEndoscopy
import Langlands.Endoscopy.CoTempered.OrderedChart

/-! # Ordered cuts with common weighted conjugacy classes -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Tempered PacketTable.Transfers
open SimultaneousTransfer LocalGroup.OrderedOrbits
open scoped Classical

universe u v w i g r o a z

namespace OrderedCutModels
attribute [local instance high] LocalGroup.conjugation

/-- Keep the quotient measures, representatives and weights with multiplicity. -/
def terms {L : LocalGroup.{g}} (R : L.ConjugacyRow) :=
  Finset.univ.val.map R.term

/-- Forget the enumeration of the regular parameter set and of the three
lists of terms, retaining the pairing of the three rows. -/
def triples {L P N : LocalGroup.{g}} (O : LocalGroup.OrderedOrbits L P N) :=
  Set.range fun δ => (terms (L := L) (O.source δ), terms (L := P) (O.pos δ),
    terms (L := N) (O.neg δ))

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}
    {D : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}} {x : Key K} {s : A (B.P x).I}
    (T : B.Operators.{u,v,w,i,g,r,o,g} F)

/-- Standard parabolics suffice on the connected groups. The component
formula for full orthogonal groups is a separate input. -/
def Standard (x : Key K) (s : A (B.P x).I) {P : Type} [Fintype P]
    (C : LocalGroup.Cuts.{g,max (g+1) r} (B.group x) (B.acting x s) P) : Prop :=
  if h : B.C.kind (B.P x).group = .evenO then T.models.Induction x s C
  else (T.chart _ h).StandardCuts (T.equiv _ h) C

/-- Geometric conditions on the co-tempered side. -/
structure Geometry (Y : D.OrderedCuts x s) : Prop where
  ambient : Standard T x s Y.ambient
  pos : Standard T (D.choice x s).pos.key 0 Y.pos
  neg : Standard T (D.choice x s).neg.key 0 Y.neg
  relabel : Nonempty (Y.rows.Relabel (D.packetRows x s))
  kinds : D.InnerKinds x s
  chart : ∃ (X : SourceSpace F) (V : StableSpace F) (m : LocalMatching X V),
    Nonempty (OrderedResidual.ProductChart Y m) ∧ Nonempty (LocalMatching.LocalSolutions.{g,z} m)
  grid : Y.GridSpan
  levi : Y.LeviCharts.{u,v,w,i,g,max (g+1) r,o,a,g,z} F
  radicals : Y.OuterRadicals
  descent : Y.MeasuredDescent
  lifts : ∀ p, ∃ L : Y.TestLifts p, L.Orbital ∧ L.CompactAverages

/-- In the same embedding coordinates the original matching chart has the
same weighted triples. Neither ordering of summands nor choice of regular
indices is prescribed. -/
def Common (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Y : D.OrderedCuts x s) (d : B.Swap x) : Prop :=
  ∀ t : A (B.P d.original).I,
    (B.P x).family.det s = (B.P d.original).family.det t →
    (D.choice d.original t).pos.key.G = (D.choice x s).pos.key.G →
    (D.choice d.original t).neg.key.G = (D.choice x s).neg.key.G →
    (D.choice d.original t).pos.factor.eta = (D.choice x s).pos.factor.eta →
    (D.choice d.original t).neg.factor.eta = (D.choice x s).neg.factor.eta →
    ∃ (Z : D.OrderedCuts d.original t) (X : SourceSpace F) (V : StableSpace F)
      (m : LocalMatching X V), Nonempty (Z.GroupChart m) ∧
        HEq (triples Y.groupOrbits) (triples Z.groupOrbits)

end OrderedCutModels

open OrderedCutModels

set_option maxHeartbeats 2400000 in
/-- Common weighted triples give orbital coverage. With the product and
Levi charts and rational standard cuts this supplies the two comparisons
at a single representative of a swapped row. -/
def OrderedCutModelsStatement : Prop :=
  (∀ {L P N : LocalGroup.{g}} (O O' : LocalGroup.OrderedOrbits L P N),
    triples O = triples O' → O.Covers O') ∧
  (OrderedCriteria.{u,v,w,i,g,max (g+1) r,o,a} →
    OrderedPacketSignsStatement.{u,v,w,i,g,max (g+1) r,o,a} →
    Classification.OrderedConnectedStatement.{u,v,w,i,g,r,o} →
    OrderedOrbitalStatement.{g,g} → Transfer.MatchingStatement.{g} →
    OrderedMatchingStatement.{u,v,w,i,g,max (g+1) r,o,a,g,z} →
    OrderedChartStatement.{u,v,w,i,g,max (g+1) r,o,a,g,z} →
    ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] {W : Type u} [Group W] [TopologicalSpace W]
      {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}
      {D : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}} {x : Key K} {s : A (B.P x).I}
      (T : B.Operators.{u,v,w,i,g,r,o,g} F) (Y : D.OrderedCuts x s) (d : B.Swap x),
      (∀ y, B.Presents y) →
      (∀ e : K = none, Nonempty (e ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
      Geometry.{u,v,w,i,g,r,o,a,z} T Y → Common F Y d → Y.Inputs T.models ∧ Y.OriginalRows d)

end Langlands.Endoscopy.CoTempered
