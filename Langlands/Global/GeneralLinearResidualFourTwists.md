# Two pairs of determinant twists in four blocks

`residual_speh_or_paired_four_twists` concerns an irreducible summand in
the canonical automorphic $L^2$ space outside the cuspidal submodule. For
a finite induced constituent presentation with four inducing blocks and
the stated irreducibility and admissibility of the cuspidal components,
the data have residual Speh shape or satisfy `HasPairedFourTwists`.

The latter condition gives a single cuspidal realization trivial on the
split centre. Its twists by the determinant norm to the four powers
$$
 t+1/2,\quad t-1/2,\quad -t+1/2,\quad -t-1/2
 \qquad (0\le t\le 1/2)
$$
have the prescribed positive-rank cuspidal classes up to a permutation.
The powers are defined by `pairedExponents`. The permutation records
multiplicities even at the endpoints. The theorem leaves open the exclusion
of the paired alternative.

## Derivation

Assume Speh shape fails. By `speh_or_equalRankPacketSupport` the inducing
classes agree with the classes of a packet evaluation under an equivalence
of index sets. Hence there are four source blocks. By `speh_of_class_equiv`
Speh shape must also fail for the packet datum. Apply `four_pattern`.
The repeated half-step becomes `pairedExponents 0` by swapping the two
middle positions, and the other pattern is `pairedExponents (r - 1/2)`.
This is `HasFourBlockPattern.paired`. The common source class theorem
`HasDatumPacketEvaluation.common` and `twist_common_class` allow every
source realization to be replaced by the first one inside its respective
twist. Composing the two reindexings gives the required permutation.
