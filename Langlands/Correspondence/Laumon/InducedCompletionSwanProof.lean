import Langlands.Correspondence.Laumon.InducedCompletionSwanReduction
import Langlands.Correspondence.Laumon.LadicSwanInductionProof
import Langlands.Correspondence.Laumon.InducedRestrictionSwanProof
import Langlands.Correspondence.Laumon.CoverPlaceDoubleCosetProof
import Langlands.Correspondence.Laumon.CoverCompletionInvariantsProof
import Langlands.Correspondence.Laumon.CoverCompletionSwanProof

/-!
# Swan conductors of an induced representation at a closed point of a curve

The local induction formula, Mackey's formula for Swan conductors, and the place and
completion comparisons give the degree-weighted Swan conductor identity for a finite cover.
-/

universe u v

namespace Langlands.Henniart.Laumon

/-- The degree-weighted Swan conductor of the induced representation at `x` is the sum
of the degree-weighted Swan conductors with the different correction at the points above `x`. -/
theorem inducedCompletionSwan : InducedCompletionSwanStatement.{u, v} :=
  inducedCompletionSwanReduction ladicSwanInduction inducedRestrictionSwan
    coverPlaceDoubleCoset coverCompletionInvariants coverCompletionSwan

end Langlands.Henniart.Laumon
