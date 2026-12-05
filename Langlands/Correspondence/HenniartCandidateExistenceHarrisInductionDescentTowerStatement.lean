import Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicStatement

/-! # Henniart candidate existence from geometry, regular induction, stable descent and tower comparison -/

set_option autoImplicit false

universe uK uW uV uP uE uQ

namespace Langlands.Henniart

open Langlands.Automorphic.Unramified Langlands.GaloisRepresentation

/-- Harris's cuspidal geometric input with multiplicity, restricted cyclic
regular induction, restricted cyclic stable descent and the restricted tower
comparison of Hecke components imply Henniart candidate existence at every
finite Galois quotient and at an independent supercuspidal carrier universe.
These are the hypotheses of `CandidateExistenceRestrictedCyclicStatement`
other than restricted supercuspidal descent and the restricted complex-place
comparison. -/
def CandidateExistenceHarrisInductionDescentTowerStatement : Prop :=
  Harris1998Theorem12CuspidalMultiplicityStatement.{0, uP, uP} →
  RestrictedCyclicRegularInductionStatement.{0, 0, uP, uP} →
  RestrictedCyclicStableDescentStatement.{0, 0, uP, uP} →
  RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uP, uP} →
  CandidateExistenceStatement.{uK, uW, uV, uE, uQ}

end Langlands.Henniart
