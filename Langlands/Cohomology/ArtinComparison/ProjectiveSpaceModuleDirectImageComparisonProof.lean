import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceComparisonReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistEmbeddingProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceComparisonLocalizationProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistComparisonProof
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytificationMonoProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistEpiReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistCechExactProof
import Langlands.Cohomology.ArtinComparison.ComplexAffineSectionLiftingProof

/-! # Degree-zero relative GAGA for the projection of projective space -/

namespace Langlands.Cohomology.ArtinComparison

/-- Degree-zero relative GAGA for `ℙⁿ_Y ⟶ Y` with `Y` reduced and locally of finite type over
`ℂ`: the comparison `(π_* F)ᵃⁿ ⟶ πᵃⁿ_* (Fᵃⁿ)` is an isomorphism at every coherent module `F`.
The reduction `projectiveSpaceModuleDirectImageComparison_of_reductions` is applied to the
twist comparison, exactness of analytification, the analytic epimorphism statement for high
twists (from Theorem B lifting and local Čech exactness through
`projectiveSpaceAnalyticTwistEpi_of_cech`), the embedding into sums of twists and the
localization to affine opens. -/
theorem projectiveSpaceModuleDirectImageComparison :
    ProjectiveSpaceModuleDirectImageComparisonStatement :=
  projectiveSpaceModuleDirectImageComparison_of_reductions
    projectiveSpaceTwistComparison
    complexModuleAnalytificationPreservesMono
    (projectiveSpaceAnalyticTwistEpi_of_cech complexModuleAnalytificationPreservesMono
      complexAffineSectionLifting projectiveSpaceTwistCechExact)
    projectiveSpaceTwistEmbedding.{0}
    projectiveSpaceComparisonLocalization

end Langlands.Cohomology.ArtinComparison
