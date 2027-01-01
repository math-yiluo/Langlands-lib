# Singular twisted orbital integrals

`twistedSingularOrbital` proves `TwistedSingularOrbitalStatement` by applying
`singularOrbitalReduction` to the four results below.

Fix an admissible character and a point with no regular model whose twisted
centralizer lies in the character kernel. The theorem `twistedOrbitMass`
supplies a subgroup of the centralizer and a compatible quotient measure.
The preimage of each compact set under the orbit map has finite measure.
The weighted restriction of a Schwartz–Bruhat test is bounded by unitarity
and vanishes outside the preimage of the compact support. This gives
integrability for every test with the same measure. Integration defines a
distribution supported on the twisted orbit, and right invariance of the
quotient measure gives its covariance.

The test map from `twistedRegularSlice` factors this distribution through a
covariant distribution supported on the null cone of a derived Lie algebra.
For each regular form on that Lie
algebra, apply the comparison to the singleton consisting of the given
test. The value after descent is a scalar multiple of a normalized
regular orbital integral. Thus a test in the regular kernel descends to
one annihilated by every such form.

The density argument in `singularOrbitalReduction` uses `adjointOffNull` for
inductive descent away from the null cone and `adjointNullHomogeneity`
for the common dilation polynomial on the cone. Its Fourier argument gives
vanishing on the descended test for every covariant distribution on the
derived algebra.
Applying this to the factorization proves the required vanishing on the
original twisted orbit.
