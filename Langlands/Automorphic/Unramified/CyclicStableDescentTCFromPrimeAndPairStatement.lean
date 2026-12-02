import Langlands.Automorphic.Unramified.CyclicPrimeStableCuspidalDescentStatement
import Langlands.Automorphic.Unramified.CyclicPrimeTwistedCuspidalObstructionStatement
import Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangePairMultiplicityStatement

/-! # Totally complex cyclic stable descent from prime descent and pair multiplicity -/

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

/-- Prime stable descent, the prime twisted obstruction and weak base-change pair
multiplicity over totally complex fields imply cyclic stable descent there.
Each premise is supplied at the levels of the original extension and the
upper part of its tower. -/
def CyclicStableDescentTCFromPrimeAndPairStatement : Prop :=
  CyclicPrimeStableCuspidalDescentTCStatement.{uF, uE, uV, uW} →
  CyclicPrimeStableCuspidalDescentTCStatement.{uE, uE, uW, uW} →
  CyclicPrimeTwistedCuspidalObstructionTCStatement.{uF, uE} →
  CyclicPrimeTwistedCuspidalObstructionTCStatement.{uE, uE} →
  CyclicWeakBaseChangePairMultiplicityTCStatement.{uF, uE, uV, uW} →
  CyclicWeakBaseChangePairMultiplicityTCStatement.{uE, uE, uW, uW} →
  CyclicStableDescentTCStatement.{uF, uE, uV, uW}

end Langlands.Automorphic.Unramified
