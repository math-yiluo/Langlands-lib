import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentReduction
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatching

/-!
# Restricted cyclic stable descent at the CM conjugate pair

The local matching theorem supplies the cusp forms used in the two-place
simple trace comparison.
-/

namespace Langlands.Automorphic.Unramified

universe uF uE uV uW

/-- Stable cuspidal descent at the given conjugate pair of non-split places. -/
theorem restrictedCyclicStableDescent :
    RestrictedCyclicStableDescentStatement.{uF, uE, uV, uW} :=
  restrictedCyclicStableDescentReduction.{uF, uE, uV, uW}
    Langlands.BaseChange.twistedSupercuspidalCuspFormMatching.{uF, uF, uF}

end Langlands.Automorphic.Unramified
