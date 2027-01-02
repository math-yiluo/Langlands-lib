import Langlands.Endoscopy.CoTempered.MixedGroupedSelection
import Langlands.Endoscopy.CoTempered.MixedLinearProducts

/-! # Selection at the actual square of segment cuts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR GeneralLinear MixedTableScope
open MixedEndpoint StarPairColumn StarPairShortening MixedTwoStages
open scoped Classical
universe t v k i g r o a w u s
set_option maxHeartbeats 4800000
open PadicField.TopologicalData StarLinearSegment MixedLinearProducts

/-- At ordinary head models the only grouping data are charts for the
listed Levis. Use the positive column of the second deletion. -/
def MixedCutSelectionStatement : Prop :=
  MixedLinearProductsStatement.{u,max g r} →
  MixedGroupedSelectionStatement.{t,v,k,i,g,r,o,a,w,u,s} →
  MixedGroupedSelection.Lemmas.{t,v,k,i,g,r,o,a,w,u,s} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K}
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
      (C : StarChain φ p) (M : JacquetTable B W) (D : TableJacquetData B F.Carrier W)
      {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
      (σ : TableOcc B) (N : ℕ) (A U I R : Module.End ℕ (TableIrr B →₀ ℕ))
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * C.d) F.Carrier))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier))
      (J₀ : Option (SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank C.ρ * (C.d-2)) F.Carrier)))
      (b : CuspidalDatum.{max g u r,u} T)
      (a₀ : GeneralLinear (D.rank C.ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank C.ρ) F.Carrier),
    Cuts b C.d C.hd a₀ (D.seg C.ρ C.d) (D.seg C.ρ (C.d-2)) S X Y J₀ →
    TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S A →
    J₀.elim (R = LinearMap.id) (fun Q =>
      TableJacquetData.InducedColumns.{t,v,k,i,g,max u r,o,w,u} D Q R) →
    (∀ (h : 0 < D.rank C.ρ) (k : 0 < D.rank C.ρ * (C.d-1))
      (e : D.rank C.ρ + D.rank C.ρ * (C.d-1) = D.rank C.ρ * C.d),
      MixedBlockExchange.Groups D (block T h k e)) →
    (2 < C.d → ∀ (h : 0 < D.rank C.ρ * (C.d-2)) (k : 0 < D.rank C.ρ * (C.d-1)),
      MixedBlockExchange.Groups D (block T h k rfl) ∧
      MixedBlockExchange.Groups D (block T k h (Nat.add_comm _ _))) →
    (∀ b : TableOcc B, InFamily σ b.key → b.key.G.degree + 2 * (D.rank C.ρ * C.d) ≤ N →
      ∃ x, ∃ P : B.Presentation x, P.residual = b.key ∧ x.G.degree ≤ N ∧ O.Compatible x ∧
        StarHeadPacket.Presents.{t,v,k,i,g,max u r,o,a,w,u} D M.L O S (Multiset.replicate 2 (C.ρ,C.d)) P) →
    ∀ (H : MixedPairTower.Result.{t,v,k,i,g,r,o,a,w,u,s} O M σ N D C.ρ C.d A U I R)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop)
      {δ : GeneralLinear (D.rank C.ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank C.ρ) F.Carrier},
    D.SegAttached T.toLocalFieldData attached → 0 < D.rank C.ρ → D.Tower → D.SupportGeometry C.ρ δ →
    TableJacquetData.PairSeries.{t,v,k,i,g,max u r,o,w,u} D C.ρ C.d A U I R →
    (∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 →
      TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D C.ρ e) →
    ∀ τ : TableOcc B, H.Ω.mem τ → τ.param M.L = C.afterEven →
    ∀ (P : MixedTailTarget.Positive.{t,v,k,i,g,r,o,w,u} M D C τ I Y)
      (θ : (B.group P.y).X ≃ₜ* (B.group P.y).X)
      (α : GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier ≃ₜ* GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier)
      (β : (B.group τ.key).X ≃ₜ* (B.group τ.key).X),
      MixedLeviDual.Geometry P.Q θ α β →
      MixedLeviDual.LinearExchange T.toLocalFieldData α X Y →
      (∀ z : B.S.Irr (B.P P.y).group, Nonempty
        ((twistedDual θ ((B.group P.y).model z)).Equiv ((B.group P.y).model z).representation)) →
      (∀ z : B.S.Irr (B.P τ.key).group, Nonempty
        ((twistedDual β ((B.group τ.key).model z)).Equiv ((B.group τ.key).model z).representation)) →
      Agrees (T := M) P.fiber P.F I ∧
      (∀ e, C.d < e → ∀ v, M.jac C.ρ e (I v) = I (M.jac C.ρ e v)) ∧
      ∀ ξ : TableOcc B, H.Ω.mem ξ → ξ.param M.L = φ → ξ.key.G.degree ≤ N →
        ∃ S : PairOccurrence.MixedSelectionTable.Segment M D H.Ω C ξ I, S.Y = H.Y

#check MixedCutSelectionStatement
end Langlands.Endoscopy.CoTempered
