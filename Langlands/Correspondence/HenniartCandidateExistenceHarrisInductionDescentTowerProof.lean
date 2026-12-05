import Langlands.Correspondence.HenniartCandidateExistenceHarrisInductionDescentTowerStatement
import Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicProof
import Langlands.Automorphic.Unramified.CyclicSupercuspidalDescentPairOrders
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceProof

/-! # Henniart candidate existence from geometry, regular induction, stable descent and tower comparison -/

set_option autoImplicit false

universe uK uW uV uP uE uQ

namespace Langlands.Henniart

open Langlands.Automorphic.Unramified

/-- The restricted cyclic candidate theorem with its supercuspidal-descent and
complex-place premises supplied by their proofs. -/
theorem candidateExistenceHarrisInductionDescentTower :
    CandidateExistenceHarrisInductionDescentTowerStatement.{uK, uW, uV, uP, uE, uQ} :=
  fun hGeometry hInduction hDescent hTower =>
    candidateExistenceRestrictedCyclic.{uK, uW, uV, uP, uE, uQ} hGeometry hInduction hDescent
      restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders.{0, 0, uP, uP} hTower
      restrictedCyclicWeakBaseChangeComplexPlace.{0, 0, uP, uP}

end Langlands.Henniart
