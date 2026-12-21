import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.JacquetOddRestriction
import Langlands.Endoscopy.ECR.EvenRestriction

/-! # Preceding derivatives from induction by one pair of blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Finsupp Multiset
open scoped Classical
universe w v a t k i g r o

/-- Branching for one pair, including the bound on the multiplicities. -/
structure SinglePair {W : Type w} {U : Type a} (S : DerivativeSystem.{w,v} W) (j : S.Rep ↪ U)
    (A : Module.End ℕ (U →₀ ℕ)) (extra : Multiset (W × ℕ)) : Prop where
  restrict : ∀ r, PairRestriction S j r A extra
  simple : ∀ r u, A (single (j r) 1) u ≤ 1

/-- Induction by the centered segment, the two endpoint deletions and the interior.
The first Jacquet constituent is needed only at multiplicity two. -/
structure SegmentPairLine {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W)
    (b : W) (d : ℕ) where
  A : Module.End ℕ (X.U →₀ ℕ)
  L : Module.End ℕ (X.U →₀ ℕ)
  R : Module.End ℕ (X.U →₀ ℕ)
  B : Module.End ℕ (X.U →₀ ℕ)
  pair : PairDerivative (X.jac b d) A L R B
  faithful : ∀ x, B x = 0 → x = 0
  source : SinglePair X.system X.code A (replicate 2 (b,d))
  shortened : SinglePair X.system X.code B (JacquetBlocks.added b d 2)
  remove : ∀ σ, 2 ≤ (X.param σ).count (b,d) → ∃ r, single (X.code σ) 1 ≤ A (single (X.code r) 1)
  first : ∀ σ, (X.param σ).count (b,d) = 2 → X.jac b d (single (X.code σ) 1) ≠ 0
  cuspidal : ∃ G, CuspidalDerivative (X.jac b d) G

/-- Both preceding derivative inputs on a packet table and the restriction data
on the even branch, obtained from single-pair comparisons. -/
def InitialPreviousStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W), T.system.Criterion → (∀ φ, SeparatesAt T.system φ) →
    (∀ b d, 2 ≤ d → (∃ σ, (b,d) ∈ T.spectrum.param σ) → Nonempty (SegmentPairLine T.spectrum b d)) →
    T.Previous ∧ (∀ σ, T.EvenPreviousAt σ) ∧
    ∀ σ b d, 2 ≤ d → 2 ≤ (T.spectrum.param σ).count (b,d) →
      Even ((T.spectrum.param σ).count (b,d)) →
      ∃ (D : PreviousDerivative (T.jac b d) (T.spectrum.code σ) ((T.spectrum.param σ).count (b,d)))
        (s r : T.system.Rep), EvenRestriction T.system T.spectrum.code (σ := σ) D s r b d

end Langlands.Endoscopy.CoTempered
end
