# Equality of the regular-cell exponents for a local lift

`kpCellCharacterSum` evaluates a multiset of tuple characters on the strictly
decreasing weights. This function determines the multiset. Indeed,
`strictWeightCharacterCoefficients_eq` recovers the coefficients of the
characters, and the coordinate values distinguish the tuples.

For a split open subgroup $I$ in the domain of a local splitting, the inverse
image of $I$ under projection is the disjoint union of kernel translates of
its lift. Projection is injective on the lifted subgroup, which gives
disjointness. Left invariance then gives `kpMap_liftSubgroup`, identifying
the mass of $I$ for the pushed measure with the kernel cardinality times the
mass of the lifted subgroup.

`IsKPCharacterLift.cellExponents` treats the Steinberg KP cocycle with
determinant twist and either indicated Hilbert symbol convention. Assume
characteristic zero, a primitive $n$-th root, rank greater than one, Mezo's
first assumption, odd $n$ prime to the residue characteristic and $|n|_F=1$.
The splitting domain contains the subgroup with diagonal reduction. Choose a
nonzero $\varpi$ of multiplicative valuation less than one.

For a character-lift pair use covering Haar measure and its pushforward.
The transfer scalar is one by `kpMatchedTraceScale_eq`. At each strict weight,
`kpProjectedRegularCellMatch` and anti-genuineness give the averaged match
required by `kpLiftTrace_of_averagedMatch`. The two distribution formulas
from `KPCellLattice` now have equal nonzero prefactors by the subgroup mass
identity. Cancelling leaves equal character sums, hence equal exponent
multisets, including all multiplicities. On the cover these exponents are
measured on the power lift itself.
