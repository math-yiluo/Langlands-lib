import Langlands.Endoscopy.CoTempered.MixedMeasuredIndex
import Langlands.Endoscopy.CoTempered.MixedMeasuredGeometry
import Langlands.Endoscopy.CoTempered.MixedAllField
import Langlands.Endoscopy.Classification.LocalReferenceMeasured

/-! # Measured ordered comparisons from the source cuts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer PrincipalCuts
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Parameter Parameter.LocalKind MainDiagram
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs _root_.CategoryTheory
open scoped Classical PointInstances CategoryTheory.MonObj
universe u g r i o w t v k a l z d
set_option maxHeartbeats 5800000
set_option maxRecDepth 4200
namespace MixedMeasuredSource
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {D : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {y : Key K} {s : A (B.P y).I}

/-- A measured source family. Only the principal entries on the two
sides and motions of the rational coordinates enter the product test. -/
structure Source (T : B.GeometricOperators.{t,v,k,i,g,r,o,g} F) (Q : Orbital.Atlas F D)
    (Z : Q.table.row.OrderedCuts y s) where
  M : Q.MeasuredRows Z
  cv : Q.Covers (D.choice y s)
  scale : ∀ δ, (M.classes.scale δ : ℂ) =
    sqrtDiscriminant (Iso.refl M.entry.m.H) (M.entry.m.E.project δ.val.val)
  ambientCoord : TransferCoordinate.{g,g,d}
  left : TransferCoordinate.{g,g,d}
  right : TransferCoordinate.{g,g,d}
  coord : M.entry.m.AtCoordinate ambientCoord
  first : Q.FactorEntry (D.choice y s).pos Z.groupOrbits.pos left
  second : Q.FactorEntry (D.choice y s).neg Z.groupOrbits.neg right
  motions : (M.reference cv scale coord first second).Motions
  ambient : T.ComponentCuts y s Z.ambient
  pos : T.ComponentCuts (D.choice y s).pos.key 0 Z.pos
  neg : T.ComponentCuts (D.choice y s).neg.key 0 Z.neg
  relabel : Nonempty (Z.rows.Relabel (Q.table.row.packetRows y s))
  kinds : Q.table.row.InnerKinds y s
  levi : ∀ p t, Nonempty (Orbital.LeviRows.{g,g,z} F (Z.leviOrbits p t))
  descent : MixedMeasuredGeometry.CommonRows Z
  weights : ∀ p, Z.WeightDescent p

end MixedMeasuredSource
open MixedMeasuredIndex MixedMeasuredSource

/-- Use the ordered sign and Weil character to compare the two choices.
A fixed representative of each induced embedding allows the measured rows
to be read at the other key in row normalization. -/
def MixedMeasuredSourceStatement : Prop :=
  MixedMeasuredIndexStatement.{t,v,k,i,g,max (g+1) r,o,a} →
  MixedAllAlign.AllAlignStatement.{u,g,max (g+1) r,i,o,w,t,v,k,a,l,u} →
  MixedAllRange.AllRangeStatement.{u,g,max (g+1) r,i,o,w,t,v,k,a,l} →
  CompleteReducibilityStatement.{u} →
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,max (g+1) r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max (g+1) r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {I : MixedKeys.Names c}
    {P : MixedKeys.Pair c I (MixedShift.replacement c.X C id rfl rfl)}
    (T : MixedAllMove.Data P) {H : StarPlace.{u,t} V} (R : StarFieldModels H (L.table K))
    (M : (L.table K).TensorCatalog R.rep)
    (ops : (L.table K).GeometricOperators.{t,v,k,i,g,r,o,g} F)
    {D : (L.table K).Transfers.{t,v,k,i,g,max (g+1) r,o,a}} (Q : Orbital.Atlas F D),
    L.transfer K = Q.table.row → Fixed D → (L.table K).TrivialEndpoint →
    MixedAllField.Realization R → I.flip = M.exchange → PacketCoordinates.InRange G c.key →
    L.PacketInput G → StandardRange (L.table K) → PacketCoordinates (L.table K) →
    (L.transfer K).WeilChoices R.rep P.x.G →
    (∀ s, ∃ Z : Q.table.row.OrderedCuts P.y s,
      Nonempty (MixedMeasuredSource.Source.{g,r,i,o,t,v,k,a,z,d} ops Q Z)) →
    ∀ s, ∃ (Y : Q.table.row.OrderedCuts P.x (T.move s)) (Z : Q.table.row.OrderedCuts P.y s),
      MixedMeasuredGeometry.Charts.{t,v,k,i,g,r,o,a,z,g,g,d} ops Q Y Z

#check MixedMeasuredSource.Source
#check MixedMeasuredSourceStatement
end Langlands.Endoscopy.CoTempered
