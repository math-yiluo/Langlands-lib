# Arithmetic genus of a componentwise normalization

An isomorphism over a field identifies the first cohomology of the two structure
sheaves. The finite-coproduct formula then computes the first cohomology dimension
of a componentwise normalization as the sum over its normalized integral
components.

`arithmeticGenus_reducedNormalization_eq_sum_partition` reindexes this sum along
a partition of the irreducible components. The reduced induced schemes on each
matched component are isomorphic because the reduced induced structure on a closed
set is unique. The isomorphism identifies the function fields and their relative
normalizations. The comparison respects the maps to the field, so the genus terms
agree. This is the cohomology calculation behind
[Stacks Project, Algebraic Curves, Lemma 18.1](https://stacks.math.columbia.edu/tag/0CE1).
