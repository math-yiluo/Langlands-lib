# Residual cuspidal data with at most three blocks and the higher case

`residual_speh_of_le_three` proves the conclusion of
`GeneralLinearResidualSpehDatumStatement` under the additional assumption that
the given inducing datum has at most three blocks. The block ranks may be
arbitrary. In `speh_or_equalRankPacketSupport`, the alternative to Speh shape
gives a detecting packet with at least three blocks and an equivalence of
index sets preserving the full twisted cuspidal classes. Counting the two sets
forces three blocks. `HasDatumPacketEvaluation.speh_three` yields the desired
shape on the packet. `speh_of_class_equiv` transports the multiset of classes
through the equivalence, preserving the witnessing cuspidal representation.

## Full intervals in arbitrary length

For any packet evaluation with exponent vector $s$ of length $b$, if some
$2|\operatorname{Re}s_k|>b-2$, then all source labels agree. Indeed, suppose
adjacent positions $u,u+1$ have different labels. Use the heights $-i$ up to
$u$ and $1-i$ thereafter, indexing from zero. They decrease weakly, and the
only tie is the chosen pair. This gives the unit separation for every pair
with equal labels, with total width at most $b-2$. Applying `ordered_bound`
with both signs contradicts the strict inequality. Induction along the
adjacent pairs gives `HasDatumPacketEvaluation.common_of_large`.

In particular, for $b>1$ a permutation of the full centred interval has a
slot with exponent $(b-1)/2$. The common label conclusion and the triviality
of the source twists on the split centre in the packet hypotheses allow
`HasCommonDatumClass.speh` to apply. This proves `speh_of_interval`.

## Restrictions on a remaining evaluation

`HasHigherMatchingSupport` collects necessary conditions for a packet of at
least three blocks to fail the Speh conclusion. The three-block result
forces at least four blocks. The complex sum vanishes by `sum_eq_zero`,
and `speh_of_interval` rules out every permutation of the centred interval.
The predicate retains the inequalities from `ordered_bound` and
`matching_bound`, and the obstructed inversion from `matching_obstruction`.
For that inversion both the source pair and its reversed image have unit
gap at the given exponent, and the source labels agree. The source pair
fails `AllowsPairShift` and is not the pair of extreme positions.

`residualSpehDatum_of_higherMatchingSupport` applies
`residualSpehDatum_of_equalRankEvaluations` and these restrictions to reduce
the unrestricted assertion to the corresponding equal-rank packet case.
The reduction does not prove the assertion for all such evaluations.
