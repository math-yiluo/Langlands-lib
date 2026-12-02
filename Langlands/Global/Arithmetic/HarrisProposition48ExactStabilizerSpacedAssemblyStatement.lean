import Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonBaseChangePremisesStatement
import Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement

/-! # The spaced exact-stabilizer Proposition 4.8 from global premises -/

set_option autoImplicit false

universe uF uV

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified Langlands.GaloisRepresentation

/-- Theorem 1.2 with multiplicity, cyclic stable descent, regular cyclic induction,
prime isobaric cyclic lifting and strong cyclic base change imply Proposition 4.8
for spaced data with the exact-stabilizer condition. -/
def Proposition48ExactStabilizerSpacedAssemblyStatement : Prop :=
  Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} →
  CyclicStableDescentTCStatement.{0, 0, uV, uV} →
  CyclicRegularInductionTCStatement.{0, 0, uV, uV} →
  CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} →
  CyclicStrongBaseChangeSupportStatement.{0, 0, 0, 0, uV, uV} →
  Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}

end Langlands.Global.Harris
