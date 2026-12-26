# Weighted integrals on the Levi interval

This is a construction of `OrbitalLevis.OrdinaryIntegrals` for the
change of places in the unipotent expansion. The ordinary unipotent
expansion comes from J. Arthur, *A measure on the unipotent variety*,
Theorem 8.1, p. 1269 and the number field discussion on p. 1273. The
added-place orbital factors and weighted splitting occur in *A stable
trace formula I. General expansions*, §2, pp. 30–34.

For the group and its proper Levis, use a pair of measured rational
series at the two sets of places. For $M<K$ inside the interval,
`IntervalIntegrals` takes a Levi induction into $K$ with source case
$M$, and the weights on the added classes. At the top these already
come from the Levi family and its enlargement. `strictMatrix` computes
the corresponding matrix with `restrictedMatrix`, using `restrictedAt`
to identify equal source cases. The diagonal uses the restriction of
labels and their measures. Entries outside the order relation are set
to zero and are never summed.

The test at $H$ is a geometric test in the original case for $H$.
The enlarged test tensors it with the specified added test, using the
ambient unit at the top. For strict inclusions the two families `old`
and `large` supply the weighted evaluations on the respective test
spaces. At equal indices `J` and `largeJ` use the measured orbital
integrals themselves. In particular the simultaneous match on original
orbital integrals is provided by the original test. Splitting on a
diagonal interval follows from the one-term sum and the tensor identity
for the measured restriction.

`Laws` requires nonvanishing of the added test integrals on the relevant
proper Levi classes, equality of the Weyl-weighted expansions on these
tests, and the splitting formula at strict inclusions. These are input
identities on the specified test families. Applying the ordinary expansion
in this form requires the weighted evaluations with the indicated central
character and test normalization. The construction does not deduce these
identities from an expansion in a different test space.

`ordinary` combines these hypotheses with semisimple support and radical
measures on the proper Levi rows. With `UnipotentBoundedStatement` and
`UnipotentInducedMeasureStatement` the measured matrix evaluates the
constant terms, and its composition with diagonal restriction gives the
required transitivity to the ambient group.
