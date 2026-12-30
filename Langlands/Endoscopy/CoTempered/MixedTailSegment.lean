import Langlands.Endoscopy.CoTempered.MixedTailRealization
import Langlands.Endoscopy.CoTempered.MixedTailTarget
import Langlands.Endoscopy.CoTempered.MixedHigherSeries
import Langlands.Endoscopy.CoTempered.MixedPairTower
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedSelectionTable

/-! # The shortened segment on the bounded packet family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet GeneralLinear
open AllFieldBZ MixedTableScope
open scoped Classical
universe t v k i o w a s
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

/-- Realize the selection segment on the given tower. Retain the character
of the specified positive family and the commutation beyond the string. -/
def MixedTailSegmentStatement : Prop :=
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    letI := T.topology
    ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
      {B : PacketTable.{t,v,k,i,0,0,o} K} {W : Type w} [DecidableEq W]
      {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (M : JacquetTable B W)
      (D : TableJacquetData B F.Carrier W) {J : PacketTable.Transfers.{t,v,k,i,0,0,o,a} B}
      (O : J.Operators) (σ : TableOcc B) (N : ℕ) (A I Z R : Module.End ℕ (TableIrr B →₀ ℕ))
      (H : MixedPairTower.Result.{t,v,k,i,0,0,o,a,w,0,s} O M σ N D C.ρ C.d A I Z R)
      (attached : W → ∀ n, SmoothRep.{0,0,0} ℂ (GeneralLinear n F.Carrier) → Prop),
      D.SegAttached T attached → D.Tower → D.PairSeries C.ρ C.d A I Z R →
      (∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 → D.FiniteInduction C.ρ e) →
      H.Ω.mem σ → σ.param M.L = φ →
      ∀ (X Y : SmoothRep.{0,0,0} ℂ (GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier))
        (U : MixedSegmentTail.Line C T D H.Y.A H.Y.B Y)
        {δ : GeneralLinear (D.rank C.ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank C.ρ) F.Carrier},
      D.SupportGeometry C.ρ δ → MixedSegmentTail.Charts C T D U.U →
      ∀ b τ : TableOcc B, H.Ω.mem b → φ = b.param M.L + Multiset.replicate C.m (C.ρ,C.d) →
      H.Ω.mem τ → τ.param M.L = C.afterEven →
      MixedSegmentTail.Presentation C T D H.Y.A H.Y.B Y M O U b →
      ∀ (P : MixedTailTarget.Positive.{t,v,k,i,0,0,o,w,0} M D C τ I X)
        (θ : (B.group P.y).X ≃ₜ* (B.group P.y).X)
        (α : GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier ≃ₜ*
          GeneralLinear (D.rank C.ρ * (C.d-1)) F.Carrier)
        (β : (B.group τ.key).X ≃ₜ* (B.group τ.key).X),
      MixedLeviDual.Geometry P.Q θ α β →
      IsAdmissible Y.representation → MixedLeviDual.LinearExchange T α Y X →
      (∀ z : B.S.Irr (B.P P.y).group, Nonempty
        ((twistedDual θ ((B.group P.y).model z)).Equiv ((B.group P.y).model z).representation)) →
      (∀ z : B.S.Irr (B.P τ.key).group, Nonempty
        ((twistedDual β ((B.group τ.key).model z)).Equiv ((B.group τ.key).model z).representation)) →
      Agrees (T := M) P.fiber P.F I ∧
      (∀ e, C.d < e → ∀ v, M.jac C.ρ e (I v) = I (M.jac C.ρ e v)) ∧
      ∃ S : PairOccurrence.MixedSelectionTable.Segment M D H.Ω C σ I, S.Y = H.Y

#check MixedTailSegmentStatement
end Langlands.Endoscopy.CoTempered
