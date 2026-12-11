import Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparisonReduction
import Langlands.Cohomology.ArtinComparison.ClosedImmersionModuleDirectImageComparisonProof
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparisonProof

/-! # The degree-zero direct-image comparison for projective morphisms -/

namespace Langlands.Cohomology.ArtinComparison

/-- **Degree-zero GAGA direct-image comparison for projective morphisms.** For an H-projective
morphism `f : X ⟶ Y` of reduced complex schemes locally of finite type and a coherent module `F`
on `X`, the direct-image comparison `(f_* F)ᵃⁿ ⟶ fᵃⁿ_* Fᵃⁿ` is an isomorphism. It factors `f` as
a closed immersion into `ℙⁿ_Y` followed by the projection, as in SGA 1, Exposé XII, 4.2. -/
theorem projectiveModuleDirectImageComparison :
    ProjectiveModuleDirectImageComparisonStatement :=
  projectiveModuleDirectImageComparison_of_closedImmersion_of_projectiveSpace
    closedImmersionModuleDirectImageComparison projectiveSpaceModuleDirectImageComparison

end Langlands.Cohomology.ArtinComparison
