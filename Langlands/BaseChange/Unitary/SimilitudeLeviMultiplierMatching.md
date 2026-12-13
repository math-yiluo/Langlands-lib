# Comparison of projected multiplier sums

`MatchesMultiplierSums` asks for equality of the ordinary and twisted sums for a fixed scalar and the centralizer normalizations induced by the same rank-one field orbit. The statement quantifies over all such scalars and orbits.

For a fibre with at most one class, `AtMostOneTwistedClass.eq_sum` computes the sum on a finite combination of double cosets from normalized evaluations of the individual tests. Common integrable orbit functions permit integration term by term. The empty case uses the assumed vanishing of the test values.

The base multiplier fibre is a singleton. The upper multiplier fibre has at most one twisted class by the cyclic norm lemma, and the rank-one orbital functional vanishes on the transfers when that fibre is empty. The two evaluation formulas thus express both sums by one linear functional on the rank-one spherical Hecke algebra. `matchesMultiplierSums_of_levi` applies this functional to the Library's `eq_sum_transferredMultiplierTest`, proving equality for the multiplier tests obtained from a Levi norm pair and arbitrary leading functionals.
