import Langlands.Geometry.Building.TorusFiltration.BaseMoyPrasadDescent
import Langlands.Geometry.Building.TorusFiltration.CohomologyProof
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadBijectiveProof

/-! # The Moy–Prasad isomorphism for tori over the base field

The base-field descent theorem gives the torus case of Kaletha–Prasad Theorem 13.5.1 (1)
using the cohomology vanishing of corrected Corollary B.10.14 and the bijectivity of
the integer-shift homomorphism in Proposition B.10.16.
-/

universe u

namespace Langlands.Geometry.Building

/-- For a torus over a nonarchimedean local field, the minimal congruent point and Lie
quotients at depths `0 < r ≤ s` are isomorphic under any of the three conditions of
Kaletha–Prasad §13.5. -/
theorem minimalCongruentBaseMoyPrasad : MinimalCongruentBaseMoyPrasadStatement.{u} :=
  minimalCongruentBaseMoyPrasad_of_cohomology_of_bijective minimalCongruentCohomology
    minimalCongruentMoyPrasadBijective

end Langlands.Geometry.Building
