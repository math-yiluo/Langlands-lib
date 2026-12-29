import Langlands.Endoscopy.CoTempered.InitialPairPackets
import Langlands.Endoscopy.CoTempered.StarPowerRow
import Langlands.Endoscopy.CoTempered.StarComponentInputs

/-! # Length-one packet comparisons in the bounded power row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind GeneralLinear
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s
set_option maxHeartbeats 5000000

/-- Geometric inputs at the label of a tempered block, including the
exceptional binary comparison. -/
structure InitialRowPackets.Models {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {W : Type w} {E : Type u} [Field E] [TopologicalSpace E]
    {R : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B} (O : R.Operators)
    {J : TableJacquetData B E W} (M : TableLabels B W) (Q : InitialTower.System J) (b : W) : Prop where
  charts : ∀ (x : Key K) (j : (B.P x).I), x.G.Tempered x.ψ → M.label x j = (b,1) →
    let c := (B.P x).block j
    (∀ y : TableOcc B, Q.useAt b y.key.G ↔ B.C.goodType (B.P y.key).group c) ∧
    InitialPairRows.Charts.{t,v,k,i,g,r,o,a,w,u} J O (J.seg b 1) c
  binary : InitialPairPackets.Binary.{t,v,k,i,g,r,o,a,w,u} R J M b
  topology : ∀ H R L, J.levi H (J.rank b) R = some L → L.InductionTopology

/-- The initial row uses all present length-one blocks and also the good
marked block for odd Arthur length when it is absent from the inducing data. -/
def InitialRowPacketsStatement : Prop :=
  StarPresentationCountsStatement.{t,v,k,i,g,max u r,o,a,w,u} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    ∀ C : Comparisons V, (L.componentClaims C).Below G → L.ComponentEarly C G →
    StarTablePairings R G →
    ∀ {Y : Type u} [Group Y] [TopologicalSpace Y]
      {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)},
    B.TensorCatalog π → PacketCoordinates B → B.OrdinaryDeterminants → StandardRange B →
    B.TrivialEndpoint →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
      {A : StarCommonField.{u,g,max g u r,i,o,t,v,k,l} B S} {W : Type w} [DecidableEq W]
      {c : StarPacketCase.{u,g,max g u r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W
        (starScope R G (A.domain (R.ops G.extension)))}
      {U : PacketTable.AubertFamily.{t,v,k,i,g,max g u r,o,s} B G.degree}
      {Z : StarRowLabels.{u,g,max u r,i,o,w,t,v,k,a,l} (L := R) (G := G) (A := A) c}
      (H : StarPowerRow.{u,g,max u r,i,o,w,t,v,k,a,l,s} (L := R) (G := G) (A := A) c U Z),
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    letI := T.topology
    let use := fun b => (∃ x : TableOcc B, (b,1) ∈ x.param H.T.L) ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀
    ∀ (J : TableJacquetData B c.X.D.factors.E.field W)
      (Q : InitialTower.System.{t,v,k,i,g,max u r,o,w,u} J)
      (att : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n c.X.D.factors.E.field) → Prop),
    Q.cap = G.degree → (∀ b, J.rank b = (c.blocks.basis b).1.val) →
    J.SegAttached T.toLocalFieldData att →
    (∀ b, use b → InitialRowPackets.Models.{u,g,max u r,i,o,w,t,v,k,a} (R.ops G.extension) H.T.L Q b) →
    (∀ b, use b → TableJacquetData.ActualInduction.{t,v,k,i,g,max u r,o,w,u} J b 1 (Q.A b)) →
    ∀ b, use b → InitialGeometry.Packets.{t,v,k,i,g,r,o,w,u} H.T Q b

end Langlands.Endoscopy.CoTempered
