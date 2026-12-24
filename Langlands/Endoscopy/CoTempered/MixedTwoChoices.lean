import Langlands.Endoscopy.CoTempered.MixedTableScope
import Langlands.Endoscopy.CoTempered.InitialBounded
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Two constituents for the new pair at the mixed endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset
open scoped Classical
universe t v k i g r o w

/-- If the new block is absent, a pair induction has exactly two constituents.
The bit changing their signs is defined on the actual occurrence set. -/
def MixedTwoChoicesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {A : MixedTail.Scope T.spectrum} {b : W} {d : ℕ}
    (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep)
    {X : Key K} (U : Fiber T.L X) (j : (B.packet X).Occ),
    MixedTableScope.Reads (T := T) A → (∀ φ, SeparatesAt A.spectrum.system φ) →
    (b,d) ∉ σ.val.param T.L → (U.occ j).param T.L = σ.val.param T.L + replicate 2 (b,d) →
    (∀ l, A.mem (U.occ l)) → (∀ i k, (B.P X).block i = (B.P X).block k →
      T.L.label X i = T.L.label X k) → Function.Surjective (B.packet X).pairing →
    ∃ l m : (B.packet X).Occ, (U.occ l).code ≠ (U.occ m).code ∧
      (U.occ l).gen T.L b d = -(U.occ m).gen T.L b d ∧
      Y.A (atom σ.val.code) = atom (U.occ l).code + atom (U.occ m).code

#check MixedTwoChoicesStatement
end Langlands.Endoscopy.CoTempered
