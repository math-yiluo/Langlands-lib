import Langlands.Endoscopy.CoTempered.InitialTableLine
import Langlands.Endoscopy.CoTempered.StarPresentationCounts

/-! # Weighted induction on a pair of good tempered keys -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR StarPairColumn InitialTableLine
open scoped Classical
universe t v k i g r o a w u

/-- Obtain the full weighted identity from a compatible presentation and
an identification of the inducing representations on a listed Levi. -/
def InitialInsertionStatement : Prop :=
  StarPresentationCountsStatement.{t,v,k,i,g,r,o,a,w,u} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] {D : TableJacquetData B E W}
    {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B} (O : J.Operators)
    (T : JacquetTable B W) (Q : InitialTower.System D) (b : W) (x y : TableOcc B)
    (p : B.Presentation y.key), p.residual = x.key → O.Compatible y.key →
    (∀ s : TableOcc B, ∀ j k, T.L.label s.key j = T.L.label s.key k →
      (B.P s.key).block j = (B.P s.key).block k) →
    (∀ j, T.L.label y.key (p.keep j) = T.L.label p.residual j) →
    Finset.univ.val.map (fun z => T.L.label y.key (p.places (.inr z))) =
      Multiset.replicate 2 (b,1) →
    D.InducedColumns (D.seg b 1) (Q.A b) →
    ∀ L, D.levi (B.P y.key).group (D.rank b) (B.P p.residual).group = some L →
      Models O p L (D.seg b 1) → Addition T Q b x y

end Langlands.Endoscopy.CoTempered
