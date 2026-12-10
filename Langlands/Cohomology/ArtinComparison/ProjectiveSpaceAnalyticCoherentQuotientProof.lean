import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGermsProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistStalkGeneration
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceHolomorphicStructureCoherentProof

/-! # Coherent analytic quotients on complex projective space -/

namespace Langlands.Cohomology.ArtinComparison

/-- Every coherent analytic module on complex projective space is a quotient of the
analytification of an algebraic vector bundle. -/
theorem projectiveSpaceAnalyticCoherentQuotient :
    ProjectiveSpaceAnalyticCoherentQuotientStatement :=
  projectiveSpaceAnalyticCoherentQuotient_of_analyticInputs
    projectiveSpaceAnalyticCohomologyFiniteAllDegrees
    projectiveSpaceHolomorphicStructureCoherent
    closedImmersionVanishingGerms

end Langlands.Cohomology.ArtinComparison
