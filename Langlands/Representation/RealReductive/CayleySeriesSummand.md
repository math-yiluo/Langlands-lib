# Choosing a component constituent with a prescribed parameter vector

`innerComponentZeroLeviInclusion` is the homomorphism used to restrict the
coefficient when one splits induction into stages and passes to the identity
component of the outer zero Levi. For parabolic pairs $Q,P$ with the split
part of $Q$ contained in that of $P$, put $B=Q.\mathrm{zeroLeviParabolic}(P)$.
The map first includes the zero Levi of the component pair of $B$ into the
zero Levi of $B$. Then `zeroLeviParabolicCoefficientEquiv` identifies the
latter with the original zero Levi of $P$. It is an open embedding because
the first inclusion is open and the second map is a homeomorphism.

The choice of a summand uses a general fact about a unitary representation
written as a finite orthogonal sum. Suppose a discrete series of the
identity component occurs by an isometry $j$, and let $b_a$ be the
summand inclusions. If all $b_a^*j$ vanished, expanding $jy$ in the sum
would give $\langle jy,jy\rangle=0$ for a nonzero $y$. Thus some $b_a^*j$
is a nonzero intertwiner. The action on the source is unitary by the
isometry $j$ and irreducible by the discrete-series hypothesis.
`exists_isometry_of_bounded_intertwiner` from `HarishChandraHilbertEmbedding`
then yields an isometric embedding into that summand. This proves
`HasSeriesVector.exists_summand` with the original Cartan and parameter.

For a unitary irreducible discrete series of the zero Levi of $P$,
`exists_componentConstituent_hasSeriesVector` first transports its specified
connected series by `HasSeriesVector.pullbackAlong`. Apply the preceding
argument to `exists_discreteSeries_componentCoefficient` for $B$ to obtain
a unitary irreducible discrete-series constituent retaining the same
ambient vector. Its inclusion in the sum witnesses `IsComponentConstituent`.
