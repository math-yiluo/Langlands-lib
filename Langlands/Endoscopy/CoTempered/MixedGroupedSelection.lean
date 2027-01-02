import Langlands.Endoscopy.CoTempered.MixedGroupedResidual
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedTailModels
import Langlands.Endoscopy.CoTempered.MixedTailTarget
import Langlands.Endoscopy.CoTempered.MixedHigherSeries
import Langlands.Endoscopy.CoTempered.MixedPairTower
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedSelectionTable

/-! # Mixed selection using grouped induction on the listed Levis -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR GeneralLinear MixedTableScope
open MixedEndpoint StarPairColumn StarPairShortening MixedTwoStages
open scoped Classical
universe t v k i g r o a w u s
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000
namespace MixedGroupedSelection

/-- The induction, duality and Jacquet comparisons used for the two deletions. -/
structure Lemmas : Prop where
  counts : StarPresentationCountsStatement.{t,v,k,i,g,max u r,o,a,w,u}
  target : MixedTailTargetStatement.{t,v,k,i,g,r,o,w,u}
  dual : MixedLeviDualStatement.{t,v,k,i,g,r,o,u}
  higher : MixedHigherSeriesStatement.{t,v,k,i,g,max u r,o,w,u}
  grouped : MixedBlockExchangeStatement.{t,v,k,i,g,r,o,w,u}
  stages : MixedTwoStagesStatement.{t,v,k,i,g,r,o,u}
  residual : MixedGroupedResidualStatement.{t,v,k,i,g,r,o,a,w,u}
  exchange : MixedShortExchangeStatement.{t,v,k,i,g,max u r,o,w,u}
  negative : MixedNegativeStatement.{t,v,k,i,g,max u r,o,u,w}
  short : MixedShortInductionStatement.{t,v,k,i,g,max u r,o,w,u}
  models : PairOccurrence.MixedTailModelsStatement.{t,v,k,i,g,max g u r,o,w,u,s}
end MixedGroupedSelection

/-- Use the ordinary upper-end deletion for the negative induction. The
positive standard character uses the column of the opposite deletion.
The ambient tower and the GL embedding use the same full model. -/
def MixedGroupedSelectionStatement : Prop :=
  MixedGroupedSelection.Lemmas.{t,v,k,i,g,r,o,a,w,u,s} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
      (C : StarChain φ p) (M : JacquetTable B W) (D : TableJacquetData B E W)
      {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
      (σ : TableOcc B) (N : ℕ) (A U I R : Module.End ℕ (TableIrr B →₀ ℕ))
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * C.d) E))
      (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E))
      (G : Block E (D.rank C.ρ) (D.rank C.ρ * (C.d-1)) (D.rank C.ρ * C.d)),
    letI := LocalFieldTopology.generalLinear_nonarchimedean E (D.rank C.ρ * C.d)
    TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S A →
    MixedBlockExchange.Groups D G →
    (∃ i : S.representation.IntertwiningMap
      (Block.product.{max g r,u} G (D.seg C.ρ C.d) Y).representation, Function.Injective i) →
    (∀ b : TableOcc B, InFamily σ b.key → b.key.G.degree + 2 * (D.rank C.ρ * C.d) ≤ N →
      ∃ x, ∃ P : B.Presentation x, P.residual = b.key ∧ x.G.degree ≤ N ∧ O.Compatible x ∧
        StarHeadPacket.Presents.{t,v,k,i,g,max u r,o,a,w,u} D M.L O S (Multiset.replicate 2 (C.ρ,C.d)) P) →
    ∀ (H : MixedPairTower.Result.{t,v,k,i,g,r,o,a,w,u,s} O M σ N D C.ρ C.d A U I R)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop)
      {δ : GeneralLinear (D.rank C.ρ) E ≃ₜ* GeneralLinear (D.rank C.ρ) E},
    D.SegAttached T attached → 0 < D.rank C.ρ → D.Tower → D.SupportGeometry C.ρ δ →
    TableJacquetData.PairSeries.{t,v,k,i,g,max u r,o,w,u} D C.ρ C.d A U I R →
    (∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 →
      TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D C.ρ e) →
    (2 < C.d →
      let n := D.rank C.ρ * (C.d-2)
      let m := D.rank C.ρ * (C.d-1)
      letI := LocalFieldTopology.generalLinear_nonarchimedean E (n+m)
      ∃ (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E))
        (F : Block E n m (n+m)) (F' : Block E m n (n+m)),
        TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S R ∧
        MixedBlockExchange.Groups D F ∧ MixedBlockExchange.Groups D F' ∧
        Nonempty ((Block.product.{max g r,u} F S Y).representation.Equiv
          (Block.product.{max g r,u} F' Y S).representation)) →
    ∀ τ : TableOcc B, H.Ω.mem τ → τ.param M.L = C.afterEven →
    ∀ (X : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E))
      (P : MixedTailTarget.Positive.{t,v,k,i,g,r,o,w,u} M D C τ I X)
      (θ : (B.group P.y).X ≃ₜ* (B.group P.y).X)
      (α : GeneralLinear (D.rank C.ρ * (C.d-1)) E ≃ₜ* GeneralLinear (D.rank C.ρ * (C.d-1)) E)
      (β : (B.group τ.key).X ≃ₜ* (B.group τ.key).X),
      MixedLeviDual.Geometry P.Q θ α β →
      IsAdmissible Y.representation → MixedLeviDual.LinearExchange T α Y X →
      (∀ z : B.S.Irr (B.P P.y).group, Nonempty
        ((twistedDual θ ((B.group P.y).model z)).Equiv ((B.group P.y).model z).representation)) →
      (∀ z : B.S.Irr (B.P τ.key).group, Nonempty
        ((twistedDual β ((B.group τ.key).model z)).Equiv ((B.group τ.key).model z).representation)) →
      Agrees (T := M) P.fiber P.F I ∧
      (∀ e, C.d < e → ∀ v, M.jac C.ρ e (I v) = I (M.jac C.ρ e v)) ∧
      ∀ ξ : TableOcc B, H.Ω.mem ξ → ξ.param M.L = φ → ξ.key.G.degree ≤ N →
        ∃ S : PairOccurrence.MixedSelectionTable.Segment M D H.Ω C ξ I, S.Y = H.Y

#check MixedGroupedSelectionStatement
end Langlands.Endoscopy.CoTempered
