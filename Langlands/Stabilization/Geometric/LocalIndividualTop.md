# Cancellation of the ambient sum at an individual parameter

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 30–31 and 34–37, compares the ordinary expansions (3.3) and the
individual expansions (3.5) on the way to the Shalika formula (3.7).
The following argument uses the comparison on the source of transfer
to cancel the full ambient contribution in (3.5).

For the expansion of `individualDifference C i` (the invariant
integral on the transfer minus the individual ambient sum), write
the extended ambient distributions on the source as \(b_j\), and
their coefficients as \(h_j(r)\). Then
\[
   \operatorname{individualTop}(b,h,r) = \sum_j h_j(r)b_j .
\]
The definition allows a finite dependent family of distributions.
`IndividualExpansion.top_iff` first uses the local induction hypotheses
to kill the intermediate Levi sum. For each test \(f\), the remaining
ambient contribution vanishes near the centre on the common regular
set exactly when the individual difference there agrees on \(f\)
with its value on the stable Shalika projection. The neighbourhood
may depend on \(f\).

## From matched points to the common regular set

`IndividualExpansion.top_of_comparison` assumes an individual
expansion, a paired source expansion at the norm of the auxiliary
centre and the source top comparison on the input \(f\). In particular,
this argument concerns an occupied source fibre. It also uses matching
and transfer parameters, the local induction hypotheses, paired
developments for prior triplets and the regular equisingular statement.
The transfer identity `MatchingLevi.individual_shalika` gives the
projected formula on the matching points near the centre. Subtracting
that identity from the individual expansion after intermediate
cancellation gives zero for the displayed sum evaluated on \(f\).

Each \(h_j\) is assumed continuous within the ambient regular set
at common regular points sufficiently near the centre. This gives
the same continuity for the finite scalar sum. The lemma
`MatchingLevi.vanish_of_near` takes an open neighbourhood of the
centre on which the matching values are zero. Its preimage under the
continuous parameter map is open. At a common regular point there,
density gives a nontrivial neighbourhood filter within the matching
points. The sum tends to its value by continuity and to zero by
eventual vanishing. Uniqueness of limits proves the claim.

## Two source criteria

* `top_of_common` uses a common supported top germ for the two source
  rows, as in noncentral descent. This gives cancellation for every
  compact input.
* `top_of_central` assumes equality of the two source rows in the
  elliptic coordinates of a translated unipotent basis. On the
  parabolic kernel `T.zeroSpace LinearMap.id` the test kills the
  remaining coordinates.

Both results concern the total evaluated sum. Neither requires linear
independence after extension or concludes that each coefficient vanishes.
