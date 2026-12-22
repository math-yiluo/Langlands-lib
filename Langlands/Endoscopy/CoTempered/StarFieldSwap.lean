import Langlands.Endoscopy.CoTempered.StarChosenSwap
import Langlands.Endoscopy.CoTempered.StarChosenSteps
import Langlands.Endoscopy.CoTempered.StarFieldLabels
import Langlands.Endoscopy.CoTempered.FieldExchange
import Langlands.Endoscopy.CoTempered.ScalarAssembly

/-! # The Jacquet comparisons over the common field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k a l s

/-- A common base on equal blocks in every assigned row. -/
structure StarBases {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {n : ℕ}
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} B n) where
  bases : U.Bases
  reads : ∀ x h c, StarReadsBases (bases x h c)
  agrees : ∀ x hx cx y hy cy j k, (B.P x).block j = (B.P y).block k →
    (bases x hx cx).base j = (bases y hy cy).base k

/-- The block, trace and weight implications used for the two rows. -/
structure StarSwapLemmas : Prop where
  exchange : FieldExchangeStatement.{u,t,v,k,i,g,r,o}
  labels : StarFieldLabelsStatement.{u,g,r,i,o,w,t,v,k,a,l}
  weights : StarAubertWeightsStatement.{u,g,r,i,o,w,t,v,k,s}
  ambient : StarAmbientWeightsStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  names : StarExchangeLabelsStatement.{u,g,r,i,o,w,t,v,k}
  swap : StarSwapStatement.{u,g,r,i,o,w,t,v,k,s}
  rows : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  joint : StarChosenSwapStatement.{u,g,r,i,o,w,t,v,k,a,l,s}

set_option maxHeartbeats 2000000 in
/-- A labeling fixed before the choice of Jacquet operators. Every Jacquet
table on these labels admits the required inducing and ambient comparisons. -/
def StarFieldSwapStatement : Prop :=
  StarSwapLemmas.{u,g,max g r,i,o,w,t,v,k,a,l,s} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    (∀ H : Index (Quadratic V), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ)) →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
    U.Assigned → StarBases U → PacketCoordinates (L.table G.extension) →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S),
    (∀ b, ∃ d, A.M.Swapped b d) →
    (∀ σ : Equiv.Perm (L.table G.extension).C.Block, (∀ b, A.M.Swapped b (σ b)) →
      ∀ x h co, SwapComponent σ (U.source x h co).swap) →
    ∀ {W : Type w} [DecidableEq W], Nonempty (W ↪ U.R.Class) →
    ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    let B := L.table G.extension
    let X := U.source c.key c.inRange.1.bound c.inRange.1.2
    ∃ (M : TableLabels B W) (Z : InitialSegmentLabels c),
      BlockTraceCatalog B ∧
      (∀ x : Key G.extension, Nonempty (StarCoordinates c.X.D.factors x.G c.T.base) ∧
        (x.G.Tempered x.ψ → ∀ e : StarCoordinates c.X.D.factors x.G c.T.base,
          Nonempty (TemperedBlockLabels M c.blocks.basis x e))) ∧
      Z.f c.mark.ρ = c.X.block ∧
      (∀ b, matrixConstituents (c.mark.ordinary.weil b) = {c.blocks.basis (Z.f b)}) ∧
      ∀ T : JacquetTable B W, T.L = M →
        ∃ (co : c.pres.residual.G.CoTempered c.pres.residual.ψ)
          (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L),
          D.I = U.R ∧ HEq D.row (U.source c.pres.residual
            ((residualBound c.pres).trans c.inRange.1.bound) co) ∧ D.dual = U.J ∧
          B.Y.group D.occ.code.1 = c.X.D.inducing.group ∧
          HEq ((B.Y.group D.occ.code.1).model (U.J.dual _ D.occ.code.2)) c.X.D.π₀ ∧
          (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
            ∃ H : JacquetAmbient c T D, HEq H.row X)

end Langlands.Endoscopy.CoTempered
