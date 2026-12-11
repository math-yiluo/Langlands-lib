# Cuspidal tests of the covering Bruhat expansion

Fix a standard parabolic family and a finite family of double coset representatives
with their standard Bruhat pieces. `CoverStandardBruhatTestExpansionStatement`
tests a regular Eisenstein constant term against an intrinsic cuspidal
automorphic function on the norm-one rational quotient of the covering Levi.
The test may be taken on any right translate of the Levi fibre.

Each tested piece is integrable. The pieces with proper target vanish in
the pairing, and the series of a piece with full target is its inner
intertwining integral. The pairing with the constant term equals the sum
of the pairings with the pieces.

The proof uses the covering geometric expansion and bounds the sum of
norms of the outer translates by the absolute Eisenstein estimate.
Continuity and both target invariances of the inner integral allow the
proper Bruhat pairing theorem to cancel the proper terms. For a full
target the outer coset space is a singleton. Rational invariance and
moderate growth pass to the translated covering Levi fibre, where cusp
decay makes the test integrable. Linearity of integration gives the
identity for the finite sum.

`coverLeviTestIntegrand_integrable_of_moderateGrowth` isolates the
integrability argument for a continuous, moderately growing section
invariant under the lifted rational parabolic.

These are the norm-one tests of Bernstein and Lapid,
*On the meromorphic continuation of Eisenstein series*, §6.2,
equation (6.8), applied to their geometric expansion (6.17) in §6.10.
[Journal article](https://doi.org/10.1090/jams/1020)
