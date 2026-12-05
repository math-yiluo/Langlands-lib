import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedOfCases
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedIntegerShift
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedDoubleDepthProof

/-! # The Galois-equivariant centralizer Moy–Prasad isomorphism over `F^ur`

This module proves `MinimalCongruentCentralizerUnramifiedIsomorphismStatement`, the centralizer
component of KP Theorem 13.5.1 (1) over the maximal unramified extension `K` of `F`, with
equivariance for `Aut(K/F)`. It combines the integer-shift case (alternative (2) of KP §13.5) and
the double-depth case (alternatives (1) and (3)) through
`minimalCongruentCentralizerUnramifiedIsomorphism_of_cases`.
-/

universe u

namespace Langlands.Geometry.Building

/-- **KP Theorem 13.5.1 (1) for the centralizer over `F^ur`, with Galois equivariance.** For
`0 < r ≤ s` satisfying one of the three alternatives of KP §13.5, there is a surjective
homomorphism `Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s` with kernel `Z(K)_{x₀,s}` that commutes with every
`σ ∈ Aut(K/F)`. Alternative (2) is the integer-shift case and alternatives (1) and (3) are the
double-depth case. -/
theorem minimalCongruentCentralizerUnramifiedIsomorphism :
    MinimalCongruentCentralizerUnramifiedIsomorphismStatement.{u} :=
  minimalCongruentCentralizerUnramifiedIsomorphism_of_cases
    minimalCongruentCentralizerUnramifiedIntegerShiftCase.{u}
    minimalCongruentCentralizerUnramifiedDoubleDepthCase.{u}

end Langlands.Geometry.Building
