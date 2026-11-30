import Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingReduction
import Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Renard VI.3.5: the represented cuspidal/remainder splitting

Every smooth complex representation of the rational points of a connected
reductive group over a nonarchimedean local field is the coproduct of a
supercuspidal subrepresentation and a subrepresentation with no nonzero
supercuspidal subquotient, supercuspidality being tested on every proper
actual rational parabolic. The proof applies the six-input reduction
`representedCuspidalRemainderSplitting_of_fixedLevelFiniteness` to condition
(KF) and the five structural theorems.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VI.3.5, objectwise two-summand form: every actual smooth complex
representation has a cuspidal/remainder splitting, in independent field
universe `u` and carrier universe `v`. -/
theorem representedCuspidalRemainderSplitting :
    RepresentedCuspidalRemainderSplittingStatement.{u, v} :=
  representedCuspidalRemainderSplitting_of_fixedLevelFiniteness
    CuspidalSupport.rationalNormKernelFixedLevelFiniteness
    GroupScheme.parabolicDynamic
    GroupScheme.smoothMaximalSplitTorusConjugacy
    GroupScheme.standardCocharacter
    GroupScheme.relativeRootSystem
    BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence

end Langlands.Aubert.General.RepresentedParabolic
