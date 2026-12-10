import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGermsProof
import Langlands.Cohomology.ArtinComparison.ProjectiveClosedSubschemeDirectImageCoherentProof
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotientReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistStalkGeneration
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceHolomorphicStructureCoherentProof

/-! # Holomorphic vector bundles on reduced projective complex schemes are quotients of
algebraic ones

Serre, *Géométrie algébrique et géométrie analytique* (1956), n° 16, Lemme 8 and the opening of
n° 17, applied to a reduced projective complex scheme through the reduction of n° 15. -/

namespace Langlands.Cohomology.ArtinComparison

/-- **Holomorphic vector bundles on reduced projective complex schemes are quotients of
algebraic vector bundles.** The analytic quotient theorem on `ℙⁿ(ℂ)` follows from Cartan–Serre
finiteness, the coherence of the holomorphic structure sheaf of `ℙⁿ(ℂ)` and the vanishing-germ
description of closed immersions; together with the coherence of direct images of holomorphic
vector bundles along closed immersions of reduced schemes into `ℙⁿ`, it gives the statement. -/
theorem projectiveAnalyticLocallyFreeQuotient : ProjectiveAnalyticLocallyFreeQuotientStatement :=
  projectiveAnalyticLocallyFreeQuotientReduction
    (projectiveSpaceAnalyticCoherentQuotient_of_analyticInputs
      projectiveSpaceAnalyticCohomologyFiniteAllDegrees
      projectiveSpaceHolomorphicStructureCoherent closedImmersionVanishingGerms)
    projectiveClosedSubschemeDirectImageCoherent

end Langlands.Cohomology.ArtinComparison
