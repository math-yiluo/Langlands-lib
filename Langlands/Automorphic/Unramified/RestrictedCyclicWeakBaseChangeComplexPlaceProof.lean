import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceReductionProof
import Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityProof

/-!
# Restricted B7

`restrictedCyclicWeakBaseChangeComplexPlace` proves
`RestrictedCyclicWeakBaseChangeComplexPlaceStatement` at independent universe levels. See the
paired Markdown.
-/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

/-- **Restricted B7.** Restricted complex-place compatibility of cyclic weak base change and of
weak induction for cuspidal classes supercuspidal at an auxiliary pair of conjugate places. The
restricted complex-place compatibility of weak lifts gives it through the restricted B7
reduction. -/
theorem restrictedCyclicWeakBaseChangeComplexPlace :
    RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{uF, uE, uV, uW} :=
  restrictedCyclicWeakBaseChangeComplexPlaceReduction
    restrictedCyclicBaseChangeComplexPlaceCompatibility

end Langlands.Automorphic.Unramified
