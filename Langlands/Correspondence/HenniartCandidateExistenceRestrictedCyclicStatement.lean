import Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerSpacedTCReductionStatement
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicReductionStatement

/-! # Henniart candidate existence from restricted cyclic transfer and geometry -/

set_option autoImplicit false

universe uK uW uV uP uE uQ

namespace Langlands.Henniart

open Langlands.Automorphic.Unramified Langlands.GaloisRepresentation

/-- The cuspidal geometric input with multiplicity and the restricted cyclic
transfer inputs of Harris's Proposition 4.8 imply candidate existence at every
finite Galois quotient and at an independent supercuspidal carrier universe. -/
def CandidateExistenceRestrictedCyclicStatement : Prop :=
  Harris1998Theorem12CuspidalMultiplicityStatement.{0, uP, uP} →
  RestrictedCyclicRegularInductionStatement.{0, 0, uP, uP} →
  RestrictedCyclicStableDescentStatement.{0, 0, uP, uP} →
  RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uP, uP} →
  RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uP, uP} →
  RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uP, uP} →
  CandidateExistenceStatement.{uK, uW, uV, uE, uQ}

end Langlands.Henniart
