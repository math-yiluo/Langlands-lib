# A uniform height estimate for covering constant terms

`CoverConstantTermHeightBoundStatement` applies to a lifted radical with compact
rational quotient over a number field and an ambient representation of positive
matrix rank. A left rational-invariant function bounded by a nonnegative power
of the matrix height has a constant term bounded by the same power. The multiplier
relating the two bounds depends on the quotient and the exponent, and works for
every function and every input bound at that exponent. The bound is for
`coverSubgroupConstantTerm` with Mathlib's total Bochner integral convention.
For an integrable quotient integrand this is the normalized quotient average.
The total integral assigns zero to a nonintegrable integrand.

The proof uses compact representatives of the rational radical quotient.
Their matrix heights are bounded, so submultiplicativity bounds the integrand
in the constant term by the input height function times a fixed factor.
The normalized compact quotient measure has mass one. This estimate yields
uniform growth control in the scalar Levi pairings.
[Bernstein–Lapid, §6.2, (6.7)–(6.8), and §8.4, (8.2b)](https://doi.org/10.1090/jams/1020)
