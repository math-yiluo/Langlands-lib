import Langlands.Automorphic.Unramified.CyclicWeakBaseChangePairMultiplicityProof

/-! # Constituent-pair multiplicities over a totally complex base field -/

set_option autoImplicit false

universe uV uW

namespace Langlands.Automorphic.Unramified

/-- The cyclic pair comparison for number fields in `Type` with a totally
complex base field. -/
theorem cyclicWeakBaseChangePairMultiplicityTCUniverseZero :
    CyclicWeakBaseChangePairMultiplicityTCUniverseZeroStatement.{uV,uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _
  exact cyclicWeakBaseChangePairMultiplicityUniverseZero.{uV,uW} F E

end Langlands.Automorphic.Unramified
