import Langlands.Endoscopy.CoTempered.MixedEndpointStages
import Langlands.Endoscopy.CoTempered.MixedNegative
import Langlands.Endoscopy.CoTempered.StarPairShortening
import Langlands.Endoscopy.CoTempered.StarSupportDerivative
import Langlands.Endoscopy.Classification.LeviSignedAction

/-! # The residual induction attached to a specified pair summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear Finsupp
open StarPairColumn StarPairShortening
open scoped Classical
universe t v k i g r o a w u

/-- Keep the inducing member fixed when taking the Jacquet module of a
summand of a realized pair induction. -/
def MixedPairResidualStatement : Prop :=
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  MixedEndpointStagesStatement.{t,v,k,i,g,r,o,u} →
  MixedNegativeStatement.{t,v,k,i,g,max u r,o,u,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
      {α : GeneralLinear (D.rank ρ) E ≃ₜ* GeneralLinear (D.rank ρ) E},
    D.Actual jac → D.SupportGeometry ρ α → (D.seg ρ d).IsIrreducible →
    ∀ (M : TableLabels B W) {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B}
      (O : J.Operators) (A : Module.End ℕ (TableIrr B →₀ ℕ))
      {x : Key K} (p : B.Presentation x), O.Compatible x →
    Data O M A (Multiset.replicate 2 (ρ,d)) p →
    ∀ {H : B.C.G} (P : TableLevi B E (B.P x).group H (D.rank ρ))
      {m : ℕ} (Q : TableLevi B E H (B.P p.residual).group m)
      (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear m E)),
    D.levi (B.P x).group (D.rank ρ) H = some P → CompactSpace (Induction.LeftQuotient Q.P) →
    MixedEndpointStages.Projection P Q (D.seg ρ d) Y (O.model p) (O.linear.product p) →
    ∀ (j : (B.packet p.residual).Occ) (s : TableIrr B),
    single s 1 ≤ A (single (tableFiber B (B.P p.residual).group ((B.packet p.residual).label j)) 1) →
    D.levi s.1 (D.rank ρ) H ≠ none ∧
      ∀ q, jac ρ d (single s 1) = single (tableFiber B H q) 1 →
        ∃ f : ((B.Y.group H).model q).representation.IntertwiningMap
          (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} Q Y
            ((B.group p.residual).model ((B.packet p.residual).label j))).representation, f ≠ 0

#check MixedPairResidualStatement
end Langlands.Endoscopy.CoTempered
