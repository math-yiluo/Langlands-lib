# Determination of a spherical spectrum by its chamber traces

`kp_spherical_spectrum_eq_of_chamberTrace` concerns two automorphic objects
for the same local general linear group, each equipped with a spherical
spectrum in the sense of `HasSphericalSpectrum`. If their expressions
`kpSphericalChamberTrace` agree for every strictly decreasing tuple of
integer orders, their unordered Satake parameters agree. No genericity or
irreducibility of the inducing principal series is required.

The proof combines the character independence in `StrictWeightCharacters`
with the subquotient bound in `UnramifiedWeylJacquetSupport.Weights`.
First the integral diagonal invariants are the entire nonzero Borel Jacquet
module by `KPSphericalJacquetCharacter`. Evaluating `borelJacquetWeightTrace`
at the zero tuple gives the trace of the identity, the positive dimension
of the invariants. Hence there exists at least one weight.

For each object, `strictWeightCharacterEvaluation_jacquetWeightMultiplicities`
at degree one expresses the Jacquet sum as an evaluation of a finite linear
combination of lattice characters. The common half-modulus is nonzero.
`strictWeightCharacterCoefficients_eq` gives equality of the complex
coefficients on every lattice character. The coefficient attached to a chosen
weight of the first object is therefore nonzero for the second object too.
Injectivity of `tupleWeightCharacter` gives the same tuple in both multisets.

For each inducing tuple, `borelJacquetMultiset_le_of_subquotient` and
`principalSeries_borelJacquetMultiset` put this common weight in its full Weyl
multiset. Thus both inducing tuples are permutations of the common weight.
`Eigenvalues.ofTuple_reindex` gives the claimed equality.
