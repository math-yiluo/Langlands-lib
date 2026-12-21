import Langlands.Endoscopy.Classification.OrderedOrbital
import Langlands.Endoscopy.Classification.OrderedLifting
import Langlands.Endoscopy.SimultaneousTransfer.SingleTransfer

/-! # Packet matching and Levi transfer in rational coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet SimultaneousTransfer LocalGroup.OrderedOrbits
universe u v w i g r o a b z
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace OrderedCuts
variable (Y : OrderedCuts D x s)

/-- Read the chosen embedding's matching relation in the single rational
datum, using separate test maps on the two sides. -/
structure GroupChart {X : SourceSpace F} {V : StableSpace F} (m : LocalMatching X V) where
  classes : Y.groupOrbits.Classes m
  source : B.S.Test (B.P x).group → X.tests.Test
  target : (D.E x s).Tests → V.tests.Test
  onSource : ∀ f, B.S.Support (B.P x) s f → classes.SourceTest f (source f)
  onTarget : ∀ t, classes.TargetTest (pair t) (target t)
  embedding : ∀ f, B.S.Support (B.P x) s f → ∀ t,
    (D.E x s).Matches f t ↔ Transfer.Matches m.A (source f) (target t)

/-- Source tests can be put in rational coordinates and every auxiliary
test can be read on the product of the two Levi groups. -/
def LeviCharts (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Prop :=
  ∀ p z, ∃ (X : SourceSpace F) (V : StableSpace F) (m : LocalMatching X V)
    (C : (Y.leviOrbits p z).Classes m),
    (∀ h, Y.Supported p h → ∃ u, C.SourceTest h u) ∧
    (∀ v, ∃ k, C.TargetTest k v) ∧
    Nonempty (LocalMatching.LocalSolutions.{b,z} m)

end OrderedCuts

/-- The group chart identifies the fixed matching relation on the packet
tests. Local solutions at the Levis give smooth transfer there. -/
def OrderedMatchingStatement : Prop :=
  OrderedOrbitalStatement.{g,b} → Transfer.MatchingStatement.{b} →
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s),
    (∀ {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V},
      Y.GroupChart m → Y.Realizes) ∧
    (Y.LeviCharts.{u,v,w,i,g,r,o,a,b,z} F → Y.LeviMatches)

end Langlands.Endoscopy.Classification.PacketTable.Transfers
