import Langlands.Endoscopy.CoTempered.OrderedChart
import Langlands.Endoscopy.Classification.AubertMeasuredRows
import Langlands.Endoscopy.Classification.AubertMeasuredLevis
import Langlands.Endoscopy.Classification.LocalReferenceProducts
import Langlands.Endoscopy.Classification.OrderedRegular

/-! # Ordered packet matching on the full connected product -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer PrincipalCuts
open scoped PointInstances CategoryTheory.MonObj Classical
universe u v w i g r o a b z c d
set_option maxHeartbeats 4000000

/-- A measured entry of the ordered atlas realizes the product chart in
row coordinates, including tests outside the pure tensors. -/
def MixedMeasuredProductStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (Q : Orbital.Atlas F D) {x : Key K} {s : A (B.P x).I} (Y : Q.table.row.OrderedCuts x s)
    (R : Q.MeasuredRows Y),
    (B.C.kind (B.P x).group = .evenO →
      B.S.component (B.P x).group R.entry.rep = (B.P x).family.det s) →
    Nonempty (OrderedResidual.ProductChart Y
      ((Orbital.Atlas.rowDatum (D := D) x s R.entry).localMatching R.central R.tori)) ∧
    Y.DenseRows ∧ ∀ C : ReferenceChart.{u,v,w,i,g,r,o,a,z,c,d} Q.table.row x s,
      C.ProductTests → Y.GridSpan

#check MixedMeasuredProductStatement
end Langlands.Endoscopy.CoTempered
