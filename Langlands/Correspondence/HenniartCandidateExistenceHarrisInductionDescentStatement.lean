import Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicStatement

/-! # Henniart candidate existence from geometry, regular induction and stable descent -/

set_option autoImplicit false

universe uK uW uV uP uE uQ

namespace Langlands.Henniart

open Langlands.Automorphic.Unramified Langlands.GaloisRepresentation

/-- Harris's cuspidal geometric input with multiplicity, restricted cyclic
regular induction and restricted cyclic stable descent imply Henniart
candidate existence at every finite Galois quotient and at an independent
supercuspidal carrier universe. These are the hypotheses of
`CandidateExistenceRestrictedCyclicStatement` other than restricted
supercuspidal descent, the restricted tower comparison of Hecke components
and the restricted complex-place comparison. -/
def CandidateExistenceHarrisInductionDescentStatement : Prop :=
  Harris1998Theorem12CuspidalMultiplicityStatement.{0, uP, uP} →
  RestrictedCyclicRegularInductionStatement.{0, 0, uP, uP} →
  RestrictedCyclicStableDescentStatement.{0, 0, uP, uP} →
  CandidateExistenceStatement.{uK, uW, uV, uE, uQ}

end Langlands.Henniart
