import Langlands.Representation.Aubert.General.RationalAssociatedLeviReduction
import Langlands.Representation.Aubert.General.RationalCorrectedSurvivingSupportProof
import Langlands.Representation.Aubert.General.RationalCorrectedOrbitRadicalProof
import Langlands.Representation.Aubert.General.RationalCorrectedOrbitModulusProof
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof
import Langlands.Representation.Aubert.General.RationalCorrectedGradedTransitionProof
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.BruhatTits.Parabolic.QuotientCompactProof

/-! # The associated-Levi Jacquet comparison on actual rational points: proof

Display (**) of Aubert's 1996 erratum (printed p.4690, Remark (1)), with the
double-coset correction of Ban–Jantzen (2016, Section 4), as a natural
isomorphism of actual smooth functors on the full support category, for every
normalizer lift of the longest representative. The conditional reduction
`rationalAssociatedLeviComparisonStatement_of_published` is applied to the
proofs of its seven inputs.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- The exact `RationalAssociatedLeviComparisonStatement` at independent
universes `u` and `v`: for every standard `I` and every normalizer lift `n` of
`longestRep I`, the actual normalized Jacquet functor `r_I` after the ambient
terminal cokernel is naturally isomorphic to `r_{I'}`, `I' = associatedSubset I`,
followed by the full-support Levi cokernel and conjugation `x ↦ σ(n⁻¹ x n)`.
All seven inputs of the conditional reduction are proved theorems. -/
theorem rationalAssociatedLeviComparison :
    RationalAssociatedLeviComparisonStatement.{u, v} :=
  rationalAssociatedLeviComparisonStatement_of_published.{u, v}
    Langlands.GroupScheme.rationalBruhat.{u}
    Langlands.BruhatTits.dynamicParabolicQuotientCompact.{u}
    rationalCorrectedSurvivingSupport.{u}
    rationalCorrectedOrbitRadicalIntersectionStatement.{u}
    rationalCorrectedOrbitSquaredModulus.{u}
    rationalCorrectedGradedVanishing.{u, v}
    rationalCorrectedGradedTransitionStatement.{u, v}

end Langlands.Aubert.General.RationalPointFamily
