import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationReduction
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationProof
import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeQuotientProof

/-! # Finite locally free holomorphic modules on proper complex schemes are algebraic -/

namespace Langlands.Cohomology.ArtinComparison

/-- **Proper GAGA for analytic vector bundles.** On a smooth proper complex scheme `R`,
every finite locally free sheaf of modules over the holomorphic functions on the complex
points of `R` is isomorphic to the analytification of a finitely presented `𝒪_R`-module. -/
theorem properAnalyticLocallyFreeAlgebraization :
    ProperAnalyticLocallyFreeAlgebraizationStatement :=
  properAnalyticLocallyFreeAlgebraizationReduction properAnalyticLocallyFreeQuotient
    properAnalyticLocallyFreeHomAlgebraization

end Langlands.Cohomology.ArtinComparison
