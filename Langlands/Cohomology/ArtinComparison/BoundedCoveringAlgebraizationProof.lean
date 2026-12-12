import Langlands.Cohomology.ArtinComparison.BoundedCoveringAlgebraization
import Langlands.Cohomology.ArtinComparison.ProperFiniteLocallyFreeGAGAProof

namespace Langlands.Cohomology.ArtinComparison

/-- A finite covering of a strict normal crossings complement with locally free
bounded holomorphic functions is realized by a finite étale scheme over the complement. -/
theorem locallyFreeBoundedFunctionsAlgebraization :
    LocallyFreeBoundedFunctionsAlgebraizationStatement :=
  locallyFreeBoundedFunctionsAlgebraization_of_properGAGA properFiniteLocallyFreeGAGA

end Langlands.Cohomology.ArtinComparison
