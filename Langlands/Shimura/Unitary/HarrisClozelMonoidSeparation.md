# Separation by multiplicative tests

`monoidCharacterSeparation` concerns a summable family of complex coefficients, with one monoid character per index and place. For each local test assume a uniform bound on the character values and a single local test realizing their complex conjugates. If the coefficient sum weighted by every finite product of local tests vanishes, then the coefficient sum vanishes on each fibre of the full character family.

`monoidFibreComparison` gives a two-sided version. Assume common bounds and conjugating tests, and assume both weighted series have the same sum for every finite product. On a fibre specified by a character family on the first side, any sum for the first series of unweighted coefficients is also a sum for the second. A fixed scalar in a comparison of traces can be included in the second coefficients.

## Origin and proof

Tuples of spherical functions admit componentwise convolution, and their external product is multiplicative but generally fails to be additive in the tuple. To apply `TraceFormula.boundedCharacterSeparation`, `linearTestCharacter` extends a monoid character to the complex monoid algebra. Induction on formal linear combinations carries over the bounds by the triangle inequality and conjugates the scalar coefficients of a conjugating test. Induction over the finite set of places extends vanishing one factor at a time by additivity and scalar multiplication of convergent sums. The monoid algebra lift is injective on characters, so their fibres are unchanged.

The comparison follows the disjoint union argument of `TraceFormula.hasSum_fibre_eq_of_hasSum_eq`. Negate the second family of coefficients and combine the two series. The empty test gives summability. Separate the combined family and use `Equiv.subtypeSum` to split its fibre back into the two fibres. Uniqueness of sums gives the claimed equality.
