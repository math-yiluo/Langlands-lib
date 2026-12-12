# Passing to finer Jacquet quotients

`quotient_refined` starts with a quotient of the normalized Jacquet module on
a coarse shape. Relative Jacquet restriction gives a quotient of the Jacquet
module for the flattened shape. As in `KPRefinedJacquetQuotientLengths`, the
proof transports both shapes to simple root subsets and applies Jacquet
restriction in stages. Pulling back the isomorphism along the inverse group
equivalence gives an actual isomorphism on the finer covered Levi. Exactness
preserves the surjection.

`unitQuotient_of_weakEigenvalue` is the analytic step in refining the maximal
shape for Zou, Lemma 3.19. Given a central weakly contracting point and an
eigenvalue of norm at least one on a Jacquet quotient, finite length and
`KPTemperedSpectra` give an irreducible quotient carrying that scalar. The
scalar is also an eigenvalue on the original Jacquet module. The necessary
inequality from `KPTemperedJacquet` therefore gives equality of the norm with
one. Genuineness descends to the quotient. Under the additional hypothesis
that a unit scalar at this point on a quotient implies the block tests, the
result is `HasUnitQuotient` on the chosen shape.
