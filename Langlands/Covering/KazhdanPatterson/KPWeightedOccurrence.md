# Occurrence in a convergent complex-weighted product trace identity

`WeightedTrace.productOccurrence` considers a finite product of local
groups. Assume a convergent sum of product traces of irreducible admissible
representations $π_{i,v}$, with arbitrary complex weights $a_i$, equals a
nonzero multiple of the product trace of an irreducible admissible tuple
$σ_v$ on every tuple of tests. Assume also that each summand factor admits
a nonzero intertwining map into the given local unitary representation.
Then some one index $i$ satisfies $π_{i,v}≃σ_v$ for every $v$.

The intertwining maps are injective by irreducibility. Pull back the inner
products and take the [local tests](KPWeightedHecke.md) for a finite set
$s$ of indices at every place. The right side is a fixed nonzero constant.
If every index fails to match somewhere, its left summand vanishes once
$s$ contains it. For $k$ places a common summable majorant is $3^k$ times
the absolute values of the summands for the tuple of reference tests.
Summability follows from the assumed `HasSum` on that tuple. Dominated
convergence for series along the filter of finite sets ordered by inclusion
now forces the constant to vanish, a contradiction.

This gives the occurrence needed in the [matching reduction](KPRankTwoMatchingReductionProof.md).
There is no assertion of uniqueness for a family with complex weights.
