# Singular occurrence from a signed Cartan numerator

The parameter comparison in `CartanZeroIdentityComponentParameter` gives a
dominant singular form and a positive system on the Cartan in the identity
component of the zero group. Its shift by the half sum of positive roots
is analytically integral. The condition on the Weyl stabilizer ensures that
the restricted parameter is nondegenerate.

The split-rank bound passes to the identity component by
`hasSplitRankAtMostOne_identityComponent_zeroReductive`. The prescribed
singular existence assertion from Knapp, *Representation Theory of
Semisimple Groups* (1986), Corollary 12.27, then gives the irreducible
unitary limit with those data.

When `⁰G` is connected, pull back this representation along the inverse
of the identity component inclusion. The whole space is the single
summand required by `IsNondegenerateLimit`. Extend the resulting
representation by the trivial character on the split component. The
restriction to `⁰G` is irreducible and unitary, so Harish-Chandra
regularity gives its character for the given Haar measure.

The assumed signed numerator formula gives a genuine seed. Its
differential agrees with the prescribed form on the Cartan in \(^{0}\mathfrak g\),
because every vector there is represented in the Cartan of the
identity component of `⁰G`. The two genuine characters then agree by
exponential surjectivity. Both sign factors in the numerator are powers of
\(-1\). The coefficient lemma groups the Weyl sum and gives the nonzero
coefficient of this character.
