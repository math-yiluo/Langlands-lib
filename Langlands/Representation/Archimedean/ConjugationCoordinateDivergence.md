# Conjugation divergences in density-normalized coordinates

The linear map `coordinateConjugationFrame` sends a Lie algebra generator to its infinitesimal conjugation vector in chart coordinates. A smooth family of generators therefore gives a smooth linear combination of the fields for a fixed basis.

On a chart whose density is preserved by those fields, infinitesimal conjugation invariance becomes annihilation of their divergence-transposed derivatives after density normalization. The theorem `eval_densityNormalizedCoordinate_conjugationDivergence_eq_zero` applies this result to a variable generator on any smaller open subdomain. Extending a test from the smaller open preserves its divergence-transposed derivative, and multiplication of the test by the smooth coefficients handles the linear combination.
