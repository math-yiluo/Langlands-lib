import Langlands.Cohomology.ArtinComparison.ComplexChartCartanTheoremBProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFromCartanB

/-! # Cartan–Serre finiteness on complex projective space -/

namespace Langlands.Cohomology.ArtinComparison

/-- Every coherent holomorphic module on complex projective space has finite-dimensional
ordinary cohomology in every degree. -/
theorem projectiveSpaceAnalyticCohomologyFiniteAllDegrees :
    ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesStatement :=
  projectiveSpaceAnalyticCohomologyFiniteAllDegrees_of_cartanB complexChartCartanTheoremB

/-- Degree-one finiteness for coherent holomorphic modules on complex projective space. -/
theorem projectiveSpaceAnalyticCohomologyFiniteness :
    ProjectiveSpaceAnalyticCohomologyFinitenessStatement := by
  intro n F hF
  exact projectiveSpaceAnalyticCohomologyFiniteAllDegrees n 1 F hF

end Langlands.Cohomology.ArtinComparison
