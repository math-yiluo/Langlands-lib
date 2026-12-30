import Langlands.Endoscopy.CoTempered.MixedTailModels
import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedBounded

/-! # The standard family for shortened tails with a full pair occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairOccurrence
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset
open MixedTableScope
open scoped Classical
universe t v k i g r o w u a
set_option maxHeartbeats 4000000

/-- Derive the rank supports and positive columns of the even predecessor
from the actual route and one standard family with infinitesimal data. -/
def MixedTailModelsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (T : JacquetTable B W) (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum)
    (G : Index (Quadratic V)) (C : StarChain φ p) (σ : TableOcc B)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (Y : InitialBounded.Segment A.spectrum C.ρ C.d),
    MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,u,a} T H A G → H.Tower →
    (∀ τ : TableOcc B, JacquetBlocks.dim H.rank (τ.param T.L) = τ.key.G.degree) →
    A.mem σ → σ.param T.L = φ →
    (∀ (l : ℕ) (s b τ : A.spectrum.Rep), C.m = 2 + 2*l → (s.val.param T.L).count (C.ρ,C.d) = 2 →
      φ = b.val.param T.L + replicate C.m (C.ρ,C.d) →
      atom s.val.code ≤ Y.A (atom b.val.code) →
      (Y.A ^ l) (atom s.val.code) = atom σ.code →
      (Y.B ^ l) (atom b.val.code) = atom τ.val.code → τ.val.param T.L = C.afterEven →
      ∃ S : MixedTailModels.Standard T H C τ.val I,
        Nonempty (MixedTailModels.Induction S s.val Y.B l)) →
    PairOccurrence.MixedBounded.Models T H A C σ I Y

#check MixedTailModelsStatement
end Langlands.Endoscopy.CoTempered.PairOccurrence
