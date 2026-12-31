import Langlands.Endoscopy.CoTempered.StarFirstOccurrence
import Langlands.Endoscopy.CoTempered.StarGeometricModels

/-! # First derivatives and recursive words in a single power row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne PacketCoordinates
open JacquetBlocks JacquetOccurrence JacquetGamma
open scoped Classical
open NonabelianSystem.DeligneHenniart StarPowerRow
universe u g r i o w t v k a l s f q j z s₁ s₂ b
set_option maxHeartbeats 6000000

/-- On the Jacquet table used to compute the powers, the same transfer
vanishing gives first-derivative support and the outside tests of both
recursive comparisons. No derivative words are required in the initial case. -/
def StarFamilyBranchStatement : Prop :=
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
    let B := L.table G.extension
    U.Assigned → B.TensorCatalog A.M.rep → PacketCoordinates B → B.OrdinaryDeterminants →
    (∀ e, B.C.arthurDim e = 1 → ∃ d, A.M.Swapped e d) →
    StarCuspidalTrace U.J A.P S A.E.segment → (∀ e, BoundedOnWeil (A.E.weil e)) →
    TableAdmissible B → J.Actual H.T.jac → J.Tower →
    J.SegAttached T.toLocalFieldData attached → J.AttachedRank attached →
    (¬ c.X.Almost P → StarFirstOccurrence.{u,g,r,i,o,w,t,v,k,a,l,s} H P J attached ∧
      (∀ σ, TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,b} H.T.L σ H.T.jac) ∧
      StarGeometricWords.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} H P) →
    (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
    JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} L (G := G) c P H.T H.D

end Langlands.Endoscopy.CoTempered
