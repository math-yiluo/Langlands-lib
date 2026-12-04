# Iwahori contraction through a local splitting

`LocalSplitData.liftSubgroup` lifts the intersection of an open subgroup
with the domain of a local splitting, and `LocalSplitData.liftOpenSubgroup`
is the same subgroup as an open subgroup of the covering topology.
Projection is injective on the lift. The lift is compact when the base
subgroup is compact.

Suppose the upper and lower radical sections agree with the local splitting
on the corresponding pieces of a base Iwahori subgroup. An Iwahori
factorization lifts by lifting each factor and using injectivity of projection
on the lifted subgroup. A central lift in the covered Levi preserves its
Levi piece. The upper and lower conjugation conditions transfer by projecting
to the corresponding base radicals, using the base conditions and identifying
each resulting lift by its radical section.

The same argument transfers exhaustion of the upper radical. For contraction
of the lower radical into a prescribed open subgroup, continuity of the lower
section supplies an identity neighbourhood downstairs. When identity
neighbourhoods of the base contain open subgroups, the base contraction into
an open subgroup inside that neighbourhood gives the required power.

For a covered general linear group, take a positive principal congruence
subgroup of the base small enough to lie in the splitting domain and to
agree with both canonical radical sections. The two conditions hold on
neighbourhoods by continuity. The base diagonal contraction holds for
this congruence subgroup. Inverse transpose preserves the subgroup,
exchanges the two radicals and sends the block scalar to its inverse.
Transporting the two contractions gives
`kpHasOppositeIwahoriContractionBasis`, at the fixed strict contracting
central element of the covered Levi and its inverse.

For the simultaneous version, the block shapes of a fixed rank are
finite. Intersect the neighbourhoods of agreement for all shapes
before choosing the principal level. The same level has unique
Iwahori factorizations throughout. Weak block contractions use the
diagonal valuation inequality on entries of the upper and lower
radicals, while strict ones also use exhaustion and contraction on
the whole radical.

This is the local splitting form of the contraction and Iwahori
factorization in Ban and Jantzen, *The Langlands quotient theorem for finite
central extensions of p-adic groups*, Lemma 2.7 (§2.3) and Proposition 2.11
(§2.4), printed pp. 319–321. As there, the lifted subgroup agrees with the
canonical liftings of the two radicals on their intersections with it. The
proofs here use the specified upper and lower sections and the actual
covering topology.
