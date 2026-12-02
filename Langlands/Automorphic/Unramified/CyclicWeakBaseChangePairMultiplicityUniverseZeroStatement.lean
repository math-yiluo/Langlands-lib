import Langlands.Automorphic.Unramified.CyclicWeakBaseChangePairMultiplicityStatement

/-! # Cyclic weak base change pair multiplicities for number fields in `Type` -/

universe uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

/-- The cyclic pair comparison with both number fields in `Type`. -/
abbrev CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement : Prop :=
  CyclicWeakBaseChangePairMultiplicityStatement.{0, 0, uV, uW}

/-- The totally complex cyclic pair comparison with both number fields in `Type`. -/
abbrev CyclicWeakBaseChangePairMultiplicityTCUniverseZeroStatement : Prop :=
  CyclicWeakBaseChangePairMultiplicityTCStatement.{0, 0, uV, uW}

end Langlands.Automorphic.Unramified
