import Langlands.Endoscopy.CoTempered.MixedAllGeometry
import Langlands.Endoscopy.Classification.OrderedRealization

/-! # Measured comparisons for the two mixed packet keys -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open SimultaneousTransfer LocalGroup.OrderedOrbits OrderedCutModels
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a z j k m
set_option maxHeartbeats 3200000

namespace MixedMeasuredGeometry
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K} {D : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}}
    {x y : Key K} {s : A (B.P y).I} {q : A (B.P x).I}

/-- Retain the original Levi groups and cuts, allowing constant-term
descent to be checked on a matching-equivalent family of Levi rows. -/
def CommonRows (Z : D.OrderedCuts y s) : Prop :=
  ∃ O : ∀ p (t : Z.rows.Weyl p), LocalGroup.OrderedOrbits (Z.ambient.cut p).leviGroup
      (Z.pos.cut (Z.rows.target p t).1).leviGroup (Z.neg.cut (Z.rows.target p t).2).leviGroup,
    (∀ p t h, Z.Supported p h → ∀ k, (O p t).Matches h k ↔ (Z.leviOrbits p t).Matches h k) ∧
    ({ Z with leviOrbits := O } : D.OrderedCuts y s).MeasuredDescent

/-- Common measured triples on the group. Only the source uses the
reference products, the parabolics and the Levi calculations. -/
structure Charts (T : B.GeometricOperators.{u,v,w,i,g,r,o,g} F) (Q : Orbital.Atlas F D)
    (Y : Q.table.row.OrderedCuts x q) (Z : Q.table.row.OrderedCuts y s) : Prop where
  common : HEq (triples Y.groupOrbits) (triples Z.groupOrbits)
  target : Nonempty (Q.MeasuredRows Y)
  source : Nonempty (Q.MeasuredRows Z)
  products : ∃ C : ReferenceChart.{u,v,w,i,g,max (g+1) r,o,a,j,k,m} Q.table.row y s, C.ProductTests
  ambient : T.ComponentCuts y s Z.ambient
  pos : T.ComponentCuts (D.choice y s).pos.key 0 Z.pos
  neg : T.ComponentCuts (D.choice y s).neg.key 0 Z.neg
  relabel : Nonempty (Z.rows.Relabel (Q.table.row.packetRows y s))
  kinds : Q.table.row.InnerKinds y s
  levi : ∀ p t, Nonempty (Orbital.LeviRows.{g,g,z} F (Z.leviOrbits p t))
  descent : CommonRows Z
  weights : ∀ p, Z.WeightDescent p

end MixedMeasuredGeometry

/-- The measured hypotheses give the ordered comparison on the atlas in
row coordinates, without a temperature restriction at either key. -/
def MixedMeasuredGeometryStatement : Prop :=
  Classification.OrderedConnectedStatement.{u,v,w,i,g,max g r,o} →
  Classification.OrderedOrthogonalStatement.{u,v,w,i,g,r,o,g} →
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K} {D : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}}
    (T : B.GeometricOperators.{u,v,w,i,g,r,o,g} F) (Q : Orbital.Atlas F D)
    (y x : Key K) (move : A (B.P y).I ≃+ A (B.P x).I),
    (∀ h, B.Presents h) →
    (∀ e : K = none, Nonempty (e ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
    (B.P x).group = (B.P y).group →
    (∀ s, (B.P x).family.det (move s) = (B.P y).family.det s) →
    (∀ s, (D.choice y s).pos.key.G = (D.choice x (move s)).pos.key.G) →
    (∀ s, (D.choice y s).neg.key.G = (D.choice x (move s)).neg.key.G) →
    (∀ s, ∃ (Y : Q.table.row.OrderedCuts x (move s)) (Z : Q.table.row.OrderedCuts y s),
      MixedMeasuredGeometry.Charts.{u,v,w,i,g,r,o,a,z,j,k,m} T Q Y Z) →
    MixedAllCommon.Geometry Q.table.row T.operators.models y x move

#check MixedMeasuredGeometry.CommonRows
#check MixedMeasuredGeometry.Charts
#check MixedMeasuredGeometryStatement
end Langlands.Endoscopy.CoTempered
