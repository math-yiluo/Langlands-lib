import Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement

/-!
# The restricted form of complex-place compatibility of cyclic weak base change

`CyclicBaseChangeComplexPlaceCompatibilityStatement` implies its restricted form
`RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement` (prime degree, a pair of
conjugate finite places with a single place above each, supercuspidal components there) at the
same universe parameters: the restricted form only adds hypotheses.
-/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

/-- The general complex-place compatibility of cyclic weak base change implies the restricted
form with prime degree and two conjugate supercuspidal places, at the same universes. -/
theorem CyclicBaseChangeComplexPlaceCompatibilityStatement.restricted
    (h : CyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r S D hS _ _ hD hBC
  exact h F E r S D hS hD hBC

end Langlands.Automorphic.Unramified
