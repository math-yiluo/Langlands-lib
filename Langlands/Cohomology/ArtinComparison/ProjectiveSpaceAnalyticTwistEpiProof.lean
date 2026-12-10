import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistEpiReduction
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytificationMonoProof
import Langlands.Cohomology.ArtinComparison.ComplexAffineSectionLiftingProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistCechExactProof

/-! # Proof of the analytic twist epimorphism statement on `ℙⁿ_Y` -/

namespace Langlands.Cohomology.ArtinComparison

/-- For an epimorphism `p : G ⟶ F` of coherent modules on `ℙⁿ_Y`, `Y` affine, reduced and
locally of finite type over `ℂ`, the analytic direct images `πᵃⁿ_* (p(k)ᵃⁿ)` are epimorphisms
for all large `k`. -/
theorem projectiveSpaceAnalyticTwistEpi : ProjectiveSpaceAnalyticTwistEpiStatement :=
  projectiveSpaceAnalyticTwistEpi_of_cech complexModuleAnalytificationPreservesMono
    complexAffineSectionLifting projectiveSpaceTwistCechExact

end Langlands.Cohomology.ArtinComparison
