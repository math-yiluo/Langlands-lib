import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorus
import Langlands.Geometry.Building.TorusFiltration.BaseMoyPrasadProof
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent

/-! # The Moy–Prasad isomorphism for a torus centralizer

This module proves the centralizer component of Kaletha–Prasad, Theorem 13.5.1 (1),
when the centralizer of the maximal split torus is a torus. It applies
`minimalCongruentCentralizerTorusIsomorphism_of_base` to descent of Lie lattices and
the torus Moy–Prasad isomorphism over the base field.
-/

universe u

open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- For a torus centralizer, the minimal congruent quotient `Z(F)_r / Z(F)_s` is
isomorphic to `𝔷_r / 𝔷_s` under the depth hypotheses of KP Theorem 13.5.1 (1). -/
theorem minimalCongruentCentralizerTorusIsomorphism :
    MinimalCongruentCentralizerTorusIsomorphismStatement.{u} :=
  minimalCongruentCentralizerTorusIsomorphism_of_base IntegralModel.lieLatticeDescent
    minimalCongruentBaseMoyPrasad

end Langlands.Geometry.Building
