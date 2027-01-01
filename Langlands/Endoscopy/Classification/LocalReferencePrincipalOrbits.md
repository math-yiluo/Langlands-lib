# Principal factors from measured connected rows

This is an internal comparison for the ordered endoscopic tests in AGIKMS
§1.6, pp. 21–22 and §5.4, pp. 102–103. It applies separately to either
principal factor of the ordered datum, including when the factors coincide.

`Principal.StableList` compares a measured connected conjugacy row with
the list of rational representatives at one regular stable point. It requires
a bijection of the indexing sets, equality of discriminants and correspondence
of conjugacy quotient measures under the principal group chart. The weight
of each row term must be its positive square root discriminant, in the
normalization used by `PrincipalCuts.Orbit`. Existence of these lists and
the lookup of the principal chart in the atlas are inputs.

The weight condition makes every coefficient of the normalized measured
row equal to one by cancellation. The principal chart preserves Haar
measure, so `Orbit.Corresponds.value_eq` identifies each integral with
the integral on the rational target. `Rational.target_value` gives the
normalized summand. Evaluating the measured row on a test extended by
zero from the connected subgroup and reindexing the sum along the given
bijection gives the stable orbital integral. Transport along the target
coordinate equality then gives the same evaluation in the transfer chart.

`Atlas.factorOfOrbits` rewrites the zero-component acting subgroup to the
identity component. Applying the calculation to every row gives the
`FactorEntry` used in `Atlas.MeasuredRows.reference`. No identity of
packet characters or prior equality of test evaluations is an input.
