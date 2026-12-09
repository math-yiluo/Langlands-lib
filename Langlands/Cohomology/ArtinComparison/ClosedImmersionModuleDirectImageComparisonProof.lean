import Langlands.Cohomology.ArtinComparison.ClosedImmersionModuleDirectImageReduction
import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGermsProof

/-! # The degree-zero direct-image comparison for closed immersions with reduced source -/

namespace Langlands.Cohomology.ArtinComparison

/-- **The closed-immersion comparison.** For a closed immersion `i : X ⟶ P` of complex schemes,
with `X` reduced and `P` locally of finite type over `ℂ`, and a coherent module `F` on `X`, the
direct-image comparison `(i_* F)ᵃⁿ ⟶ iᵃⁿ_* Fᵃⁿ` is an isomorphism. It is the reduction
`closedImmersionModuleDirectImageComparison_of_vanishingGerms` applied to the analytic
Nullstellensatz `closedImmersionVanishingGerms`. -/
theorem closedImmersionModuleDirectImageComparison :
    ClosedImmersionModuleDirectImageComparisonStatement :=
  closedImmersionModuleDirectImageComparison_of_vanishingGerms closedImmersionVanishingGerms

end Langlands.Cohomology.ArtinComparison
