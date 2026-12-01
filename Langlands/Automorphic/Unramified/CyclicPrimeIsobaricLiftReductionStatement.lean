import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement
import Langlands.Automorphic.Unramified.CyclicPrimeJointRankInductionStatement

/-! # Arthur–Clozel III.4.2(a) from the joint rank induction -/

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

/-- Going up at every positive rank and Euler constituent recovery over the upper field
imply Arthur–Clozel III.4.2(a) over arbitrary number fields: for `E/F` Galois of prime
degree and a Hecke character `η` with norm kernel, a cuspidal class with unitary central
character that is not fixed by the determinant twist by `η` has exactly one weak base change
among unitary isobaric data, and that base change is cuspidal. -/
def CyclicPrimeIsobaricLiftReductionStatement : Prop :=
  CyclicPrimeJointRankInductionStatement.{uF, uE, uV, uW} →
  CuspidalEulerConstituentRecoveryStatement.{uE, uW} →
    CyclicPrimeIsobaricLiftStatement.{uF, uE, uV, uW}

end Langlands.Automorphic.Unramified
