import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteness

/-! # Cartan–Serre finiteness on complex projective space -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- In every degree, the cohomology of a coherent holomorphic module on complex projective
space is finite-dimensional over `ℂ`. -/
def ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesStatement : Prop :=
  ∀ (n q : ℕ)
    (F : SheafOfModules.{0} (complexHolomorphicRings (complexProjectiveSpace n complexBasePoint))),
    F.IsCoherent →
      Module.Finite ℂ ((complexAnalyticModuleCohomology
        (complexProjectiveSpace n complexBasePoint) q).obj F : Type)

end Langlands.Cohomology.ArtinComparison
