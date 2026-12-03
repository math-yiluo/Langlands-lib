import Langlands.Correspondence.Laumon.TorsionInducedCompletionSwanReduction
import Langlands.Correspondence.Laumon.CoverPlaceDoubleCosetProof
import Langlands.Correspondence.Laumon.CoverCompletionInvariantsProof
import Langlands.Correspondence.Laumon.CoverCompletionUpperRamificationProof

/-!
# Swan induction for finite additive actions on curves
-/

universe u v

namespace Langlands.Henniart.Laumon

/-- The degree-weighted Swan induction formula for the finite cover. -/
theorem torsionInducedCompletionSwan : TorsionInducedCompletionSwanStatement.{u, v} :=
  torsionInducedCompletionSwanReduction coverPlaceDoubleCoset coverCompletionInvariants
    coverCompletionUpperRamification

end Langlands.Henniart.Laumon
