# Reduction to independent constructions at each level

`BlockExistenceStatement` is the first conclusion of
[`BlockRegularityStatement`](BlockRegularity.md), with its full
quantification. For a characteristic-zero nonarchimedean local field,
a rational chamber system, a tempered twisted representation and a full
height lattice, it requires a weight block for every open subgroup of
the common compact subgroup. In particular it retains `StandardPair`
with the weak integrals in both directions, the wall conditions and the
Laurent presentation of the weight without poles on the unitary torus.

`BlockComparisonStatement` asserts that this conclusion alone implies
the whole `BlockRegularityStatement`. Thus the ambient invariance and
the comparison for arbitrary choices of the two blocks, even at singular
parameters, follow from existence at each level. The reason to consider
this implication is that the intersection of two open subgroups supplies
a third level containing both spaces of fixed vectors. The comparison
then reduces to restricting the individual standard integrals and showing
that constant changes of measure cancel in the chamber weights. This is
an internal reduction of the two assertions in `BlockRegularity`.
