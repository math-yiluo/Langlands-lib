import Langlands.Endoscopy.CoTempered.StarPowerRow
import Langlands.Endoscopy.CoTempered.TableCuspidal
import Langlands.Endoscopy.CoTempered.StarRecursiveModels

/-! # First derivatives at the assigned tempered occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s z
set_option maxHeartbeats 1800000

/-- Compare the maximal parabolics and the exponents on the table group.
The source of the reflection is the assigned Aubert dual on that group. -/
def StarFirstOccurrence {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c} (H : StarPowerRow c U Z) (P : c.X.Parabolics) :
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    letI := T.topology
    TableJacquetData (L.table G.extension) c.X.D.factors.E.field W →
    (W → ∀ n, SmoothRep.{0,u,max g r} ℂ (GeneralLinear n c.X.D.factors.E.field) → Prop) → Prop :=
  let T := fieldData c.X.D.factors.F c.X.D.factors.E
  letI := T.topology
  fun J attached =>
    let B := L.table G.extension
    let x := H.D.occ
    let Y := B.Y.group x.code.1
    let π := Y.model x.code.2
    let π' := Y.model (U.J.dual _ x.code.2)
    ∃ C : ClassicalParabolics c.X.D.factors.E.field Y.X,
      HEq C P ∧ J.LeviMatch x.code.1 C ∧
      C.AubertExponentReflection T.toLocalFieldData π' π ∧
      C.CasselmanNonnegative T.toLocalFieldData π ∧
      C.GoodParitySupport T.toLocalFieldData π attached (x.param H.T.L)

/-- The actual table detects the first derivative and gives support at
positive exponents from vanishing of transfer at missing blocks. -/
def StarFirstOccurrenceStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c} (H : StarPowerRow c U Z) (P : c.X.Parabolics),
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    letI := T.topology
    ∀ (J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g r} ℂ (GeneralLinear n c.X.D.factors.E.field) → Prop),
    TableAdmissible (L.table G.extension) → J.Actual H.T.jac →
    J.SegAttached T.toLocalFieldData attached → J.AttachedRank attached →
    TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,z} H.T.L H.D.occ H.T.jac →
    StarFirstOccurrence.{u,g,r,i,o,w,t,v,k,a,l,s} H P J attached →
    Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)

end Langlands.Endoscopy.CoTempered
