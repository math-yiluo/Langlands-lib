import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotientProof
import Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparisonProof

/-! # Algebraic models for holomorphic vector bundles on reduced projective complex schemes -/

namespace Langlands.Cohomology.ArtinComparison

/-- **Projective GAGA for vector bundles.** On a reduced complex scheme `X` whose structure
morphism is H-projective, every finite locally free module over the holomorphic functions on
`X(ℂ)` is isomorphic to the analytification of a coherent `𝒪_X`-module (J.-P. Serre,
*Géométrie algébrique et géométrie analytique*, n° 12, Théorème 3, for vector bundles). The
reduction `projectiveAnalyticLocallyFreeAlgebraizationReduction` is applied to the analytic
Theorem A `projectiveAnalyticLocallyFreeQuotient` and to the algebraicity of morphisms, which
`projectiveAnalyticLocallyFreeHomAlgebraizationReduction` derives from the degree-zero
direct-image comparison `projectiveModuleDirectImageComparison`. -/
theorem projectiveAnalyticLocallyFreeAlgebraization :
    ProjectiveAnalyticLocallyFreeAlgebraizationStatement :=
  projectiveAnalyticLocallyFreeAlgebraizationReduction
    projectiveAnalyticLocallyFreeQuotient
    (projectiveAnalyticLocallyFreeHomAlgebraizationReduction
      projectiveModuleDirectImageComparison)

end Langlands.Cohomology.ArtinComparison
