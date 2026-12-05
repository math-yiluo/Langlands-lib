# Proof of candidate existence from geometry, regular induction and stable descent

The theorem `Langlands.Henniart.candidateExistenceHarrisInductionDescent`
proves
[`CandidateExistenceHarrisInductionDescentStatement`](HenniartCandidateExistenceHarrisInductionDescentStatement.md)
at all six universe levels `uK uW uV uP uE uQ`.

The proof takes the three hypotheses of the statement: Harris's geometric
input with multiplicity, restricted cyclic regular induction and restricted
cyclic stable descent. It applies
[`candidateExistenceRestrictedCyclic`](HenniartCandidateExistenceRestrictedCyclicProof.md),
the proof of `CandidateExistenceRestrictedCyclicStatement`, to them and to
three theorems without premises, each instantiated at the universe levels
`{0, 0, uP, uP}` that the restricted cyclic statement uses:

- `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders`
  for the restricted supercuspidal descent hypothesis
  `RestrictedCyclicWeakBaseChangeSupercuspidalStatement`;
  [Supercuspidal descent from the pair gamma orders](../Automorphic/Unramified/CyclicSupercuspidalDescentPairOrders.md)
- `Langlands.Automorphic.Unramified.restrictedTowerBaseChangeHeckeComponent`
  for the restricted tower comparison hypothesis
  `RestrictedTowerBaseChangeHeckeComponentStatement`;
  [Restricted tower comparison](../Automorphic/Unramified/RestrictedTowerBaseChangeHeckeComponentProof.md)
- `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeComplexPlace`
  for the restricted complex-place hypothesis
  `RestrictedCyclicWeakBaseChangeComplexPlaceStatement`.
  [Restricted complex-place comparison](../Automorphic/Unramified/RestrictedCyclicWeakBaseChangeComplexPlaceProof.md)

The arguments are passed in the order of the restricted cyclic statement:
geometry, regular induction, stable descent, supercuspidal descent, tower
comparison, complex place. The proof is a single term with no further
steps.
