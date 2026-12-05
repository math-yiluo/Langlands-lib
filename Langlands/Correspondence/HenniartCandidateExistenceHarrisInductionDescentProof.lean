import Langlands.Correspondence.HenniartCandidateExistenceHarrisInductionDescentStatement
import Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicProof
import Langlands.Automorphic.Unramified.CyclicSupercuspidalDescentPairOrders
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceProof
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentProof

/-! # Henniart candidate existence from geometry, regular induction and stable descent -/

set_option autoImplicit false

universe uK uW uV uP uE uQ

namespace Langlands.Henniart

open Langlands.Automorphic.Unramified

/-- The restricted cyclic candidate theorem with its supercuspidal-descent,
tower-comparison and complex-place premises supplied by their proofs. -/
theorem candidateExistenceHarrisInductionDescent :
    CandidateExistenceHarrisInductionDescentStatement.{uK, uW, uV, uP, uE, uQ} :=
  fun hGeometry hInduction hDescent =>
    candidateExistenceRestrictedCyclic.{uK, uW, uV, uP, uE, uQ} hGeometry hInduction hDescent
      restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders.{0, 0, uP, uP}
      restrictedTowerBaseChangeHeckeComponent.{0, 0, uP, uP}
      restrictedCyclicWeakBaseChangeComplexPlace.{0, 0, uP, uP}

end Langlands.Henniart
