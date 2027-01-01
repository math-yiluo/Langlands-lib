import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedTailModels
import Langlands.Endoscopy.CoTempered.MixedTailTarget
import Langlands.Endoscopy.CoTempered.MixedHigherSeries
import Langlands.Endoscopy.CoTempered.MixedPairTower
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedSelectionTable
import Langlands.Endoscopy.CoTempered.StarPresentationCounts
import Langlands.Endoscopy.CoTempered.MixedBlockExchange

/-! # Pair insertions and selection on a common bounded tower -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR GeneralLinear MixedTableScope
open MixedEndpoint StarPairColumn StarPairShortening MixedTwoStages
open scoped Classical
universe t v k i g r o a w u s
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000
namespace MixedTowerSelection

/-- Comparisons of full and shortened induction, and the projected derivative laws. -/
structure Lemmas : Prop where
  counts : StarPresentationCountsStatement.{t,v,k,i,g,max u r,o,a,w,u}
  target : MixedTailTargetStatement.{t,v,k,i,g,r,o,w,u}
  dual : MixedLeviDualStatement.{t,v,k,i,g,r,o,u}
  higher : MixedHigherSeriesStatement.{t,v,k,i,g,max u r,o,w,u}
  grouped : MixedBlockExchangeStatement.{t,v,k,i,g,r,o,w,u}
  stages : MixedTwoStagesStatement.{t,v,k,i,g,r,o,u}
  induction : MixedTailInductionStatement.{t,v,k,i,g,r,o,a,w,u}
  residual : MixedPairResidualStatement.{t,v,k,i,g,r,o,a,w,u}
  exchange : MixedShortExchangeStatement.{t,v,k,i,g,max u r,o,w,u}
  endpoint : MixedEndpointStagesStatement.{t,v,k,i,g,r,o,u}
  negative : MixedNegativeStatement.{t,v,k,i,g,max u r,o,u,w}
  short : MixedShortInductionStatement.{t,v,k,i,g,max u r,o,w,u}
  models : PairOccurrence.MixedTailModelsStatement.{t,v,k,i,g,max g u r,o,w,u,s}

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (M : JacquetTable B W) (D : TableJacquetData B E W)
    {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
    (A : Module.End ℕ (TableIrr B →₀ ℕ))
    (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E))

/-- A pair insertion with its linear model. The endpoint coefficient is
needed only over the parameter stripped of all bottom copies. -/
structure Insertion (b : TableOcc B) (N : ℕ) where
  x : Key K
  pres : B.Presentation x
  base : pres.residual = b.key
  bound : x.G.degree ≤ N
  compatible : O.Compatible x
  src : MixedTable.Fiber M.L pres.residual
  tgt : MixedTable.Fiber M.L x
  keep : ∀ j, M.L.label x (pres.keep j) = M.L.label pres.residual j
  insert : Finset.univ.val.map (fun z => M.L.label x (pres.places (.inr z))) =
    Multiset.replicate 2 (C.ρ,C.d)
  L : TableLevi B E (B.P x).group (B.P pres.residual).group (D.rank C.ρ * C.d)
  listed : D.levi (B.P x).group (D.rank C.ρ * C.d) (B.P pres.residual).group = some L
  π : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * C.d) E)
  model : StarPairColumn.Models.{t,v,k,i,g,max u r,o,a,u} O pres L π
  columns : TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D π A
  cut : φ = b.param M.L + Multiset.replicate C.m (C.ρ,C.d) →
    ∃ H, ∃ (P : TableLevi B E (B.P x).group H (D.rank C.ρ))
      (Q : TableLevi B E H (B.P pres.residual).group (D.rank C.ρ * (C.d-1))),
      D.levi (B.P x).group (D.rank C.ρ) H = some P ∧
      D.levi H (D.rank C.ρ * (C.d-1)) (B.P pres.residual).group = some Q ∧
      CompactSpace (Induction.LeftQuotient Q.P) ∧
      MixedEndpointStages.Projection P Q (D.seg C.ρ C.d) Y (O.model pres) (O.linear.product pres)
end MixedTowerSelection
open MixedTowerSelection

/-- The insertion supplies the raising hypothesis before choosing a tower.
On any resulting tower, the starting occurrence may vary within its scope. -/
def MixedTowerSelectionStatement : Prop :=
  Lemmas.{t,v,k,i,g,r,o,a,w,u,s} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
      (C : StarChain φ p) (M : JacquetTable B W) (D : TableJacquetData B E W)
      {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
      (σ : TableOcc B) (N : ℕ) (A I Z R : Module.End ℕ (TableIrr B →₀ ℕ))
      (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) E)),
    (∀ b : TableOcc B, InFamily σ b.key → b.key.G.degree + 2 * (D.rank C.ρ * C.d) ≤ N →
      Nonempty (Insertion.{t,v,k,i,g,r,o,a,w,u} C M D O A Y b N)) →
    (∀ b : TableOcc B, InFamily σ b.key → b.key.G.degree + 2 * (D.rank C.ρ * C.d) ≤ N →
      Raise O M.L A (Multiset.replicate 2 (C.ρ,C.d)) b N) ∧
    ∀ (H : MixedPairTower.Result.{t,v,k,i,g,r,o,a,w,u,s} O M σ N D C.ρ C.d A I Z R)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop)
      {δ : GeneralLinear (D.rank C.ρ) E ≃ₜ* GeneralLinear (D.rank C.ρ) E},
    D.SegAttached T attached → 0 < D.rank C.ρ → D.Tower → D.SupportGeometry C.ρ δ →
    TableJacquetData.PairSeries.{t,v,k,i,g,max u r,o,w,u} D C.ρ C.d A I Z R →
    (∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 →
      TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D C.ρ e) →
    (2 < C.d →
      let n := D.rank C.ρ * (C.d-2)
      let m := D.rank C.ρ * (C.d-1)
      letI := LocalFieldTopology.generalLinear_nonarchimedean E (n+m)
      (∀ G, ∃ H P, D.levi H n G = some P) ∧ (∀ G, ∃ H P, D.levi H m G = some P) ∧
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

#check MixedTowerSelectionStatement
end Langlands.Endoscopy.CoTempered
