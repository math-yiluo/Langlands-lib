# The lower integral level

`SimilitudeIntegralDatum.comparison` uses the specific integral matrix chart
of `SimilitudeIntegralDatum` to identify the local groups with the groups
in the unramified model. `base_level` proves that the ordinary integral
coordinate subgroup pulls back to the lower hyperspecial subgroup in this
comparison. This is a local compatibility calculation for the unit test in
the global comparison.

`IntegralBasis.compactPowers_completion` identifies elements with relatively
compact powers in a finite completion with its adic integers by comparing
the normalized valuation with the adic valuation. `base_matrix` applies this
criterion componentwise. The algebra entry formula for the comparison and
the integral chart hypothesis identify the basis lattice with the matrix
order.

`IntegralBasis.values_iff_level` treats the four families of coordinates.
The lattice conditions for the element and its inverse imply level
membership. Conversely the powers of both elements lie in the compact
level, so their multiplier values have compact powers by continuity.
`base_level` uses the multiplier formula of the comparison and the valuation
criterion to get the last two integrality conditions.
