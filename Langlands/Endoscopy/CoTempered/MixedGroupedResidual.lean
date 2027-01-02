import Langlands.Endoscopy.CoTempered.MixedBlockExchange
import Langlands.Endoscopy.CoTempered.MixedNegative
import Langlands.Endoscopy.CoTempered.StarHeadPacket
import Langlands.Endoscopy.Classification.LeviSignedAction

/-! # The negative residual induction from grouping the positive endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear Finsupp
open StarPairColumn StarPairShortening MixedTwoStages
open scoped Classical
universe t v k i g r o a w u
set_option maxHeartbeats 3000000

/-- Retain the inducing occurrence when a full segment embeds into the product
of its upper endpoint and the negative segment. Grouping is required for the
listed Levis, allowing the packet model to be conjugate to the listed one. -/
def MixedGroupedResidualStatement : Prop :=
  StarPresentationCountsStatement.{t,v,k,i,g,max u r,o,a,w,u} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  MixedTwoStagesStatement.{t,v,k,i,g,r,o,u} →
  MixedNegativeStatement.{t,v,k,i,g,max u r,o,u,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
      {α : GeneralLinear (D.rank ρ) E ≃ₜ* GeneralLinear (D.rank ρ) E},
    D.Tower → D.Actual jac → D.SupportGeometry ρ α → (D.seg ρ d).IsIrreducible →
    ∀ (M : TableLabels B W) {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B}
      (O : J.Operators) (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)),
    let n := D.rank ρ
    let m := n * (d-1)
    let l := n * d
    letI := LocalFieldTopology.generalLinear_nonarchimedean E l
    ∀ (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear l E))
      (X : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear m E)) (F : Block E n m l),
    TableJacquetData.PairSeries.{t,v,k,i,g,max u r,o,w,u} D ρ d A U Z I →
    TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S A →
    MixedBlockExchange.Groups D F →
    (∃ i : S.representation.IntertwiningMap
      (Block.product.{max g r,u} F (D.seg ρ d) X).representation, Function.Injective i) →
    ∀ (b : TableOcc B) {x : Key K} (p : B.Presentation x), p.residual = b.key → O.Compatible x →
    StarHeadPacket.Presents.{t,v,k,i,g,max u r,o,a,w,u} D M O S (Multiset.replicate 2 (ρ,d)) p →
    ∀ s : TableIrr B, single s 1 ≤ A (single b.code 1) →
    ∃ H, ∃ Q : TableLevi B E H b.code.1 m, D.levi H m b.code.1 = some Q ∧
      D.levi s.1 n H ≠ none ∧
      ∀ q, jac ρ d (single s 1) = single (tableFiber B H q) 1 →
        ∃ f : ((B.Y.group H).model q).representation.IntertwiningMap
          (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} Q X
            ((B.Y.group b.code.1).model b.code.2)).representation, f ≠ 0

#check MixedGroupedResidualStatement
end Langlands.Endoscopy.CoTempered
