# The centralizer Moy–Prasad isomorphism over `F^ur` from its two cases

At an arbitrary universe, `minimalCongruentCentralizerUnramifiedIsomorphism_of_cases`
derives `MinimalCongruentCentralizerUnramifiedIsomorphismStatement` from
`MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement` and
`MinimalCongruentCentralizerUnramifiedDoubleDepthCaseStatement`. The
conclusion is the centralizer isomorphism over `K = F^ur` with Galois
equivariance.

The proof uses `minimalCongruentCentralizerUnramifiedIsomorphism_of_forall`,
which derives the original statement from the fixed-data predicate
`MinimalCongruentCentralizerUnramifiedIsomorphismAt P hZ r s` for all data
satisfying `0 < r ≤ s` and `MoyPrasadAlternative F G r s`. After introducing
the data, it records by `rfl` that the local definitions `ZK`, `zK` and
`conjLie` are respectively the named subgroup, the named Lie lattice and
the Lie action in the predicate. It restates the goal using these local
definitions, clears their values, substitutes the corresponding forms and
closes the goal with the hypothesis at reducible transparency. The
substitution lets Lean match the named terms without repeatedly unfolding
the base-changed group schemes and their limits. The proof uses local
transparency settings and a `maxHeartbeats` bound of 400000.

The assembly theorem applies this restatement and splits
`MoyPrasadAlternative` into its three disjuncts. The second disjunct directly
supplies the integer-shift case. The first and third supply the left and
right branches, respectively, of the double-depth case.

The division follows §13.5 and the proof of Theorem 13.5.1 (1), printed
pp. 474–476 (PDF pp. 505–507), in `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The Lean proof implements the logical assembly of the case statements.
