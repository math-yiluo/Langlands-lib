import Langlands.Endoscopy.CoTempered.StarAmbientWeights
import Langlands.Endoscopy.CoTempered.StarExchangeLabels
import Langlands.Endoscopy.CoTempered.JacquetTraceRows

/-! # Simultaneous Jacquet comparisons for the two Aubert rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open scoped Classical
universe u g r i o w t v k a l s

/-- One inducing comparison works also for the ambient row whenever
both inserted blocks are of good type. -/
def StarChosenSwapStatement : Prop :=
  StarAubertWeightsStatement.{u,g,r,i,o,w,t,v,k,s} →
  StarAmbientWeightsStatement.{u,g,r,i,o,w,t,v,k,a,l,s} →
  StarExchangeLabelsStatement.{u,g,r,i,o,w,t,v,k} →
  StarSwapStatement.{u,g,r,i,o,w,t,v,k,s} →
  JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators} {W : Type w}
    [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (T : JacquetTable B W)
    {I : InfinitesimalData.{t,v,k,s} B.C} (U : B.Duality)
    {X : B.AubertRow I c.key} {Y : B.AubertRow I c.pres.residual}
    (A : X.Bases) (F : Y.Bases) (σ : Equiv.Perm B.C.Block),
    X.Assigned U → Y.Assigned U → (∀ x, B.Presents x) → BlockTraceCatalog B →
    (∀ x : Key K, LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) →
    (∀ x, ExchangesAt B x σ) → SwapComponent σ X.swap → SwapComponent σ Y.swap →
    TemperedBlockLabels T.L c.blocks.basis Y.swap.original c.T.field₀ →
    TemperedBlockLabels T.L c.blocks.basis X.swap.original c.T.field →
    StarReadsBases A → StarReadsBases F → Nonempty (W ↪ I.Class) →
    (∀ j, A.base (c.pres.keep j) = F.base j) →
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Function.Injective (B.packet X.swap.original).pairing) →
    ∃ D : JacquetSwap.{u,g,r,i,o,w,t,v,k,s} c.blocks T.L,
      D.I = I ∧ HEq D.row Y ∧ D.dual = U ∧ D.occ.key = Y.swap.original ∧
      B.Y.group D.occ.code.1 = c.X.D.inducing.group ∧
      HEq ((B.Y.group D.occ.code.1).model (U.dual _ D.occ.code.2)) c.X.D.π₀ ∧
      (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
        ∃ H : JacquetAmbient c T D, HEq H.row X)

end Langlands.Endoscopy.CoTempered
