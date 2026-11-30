# Concordant traces for one-dimensional norm pullbacks

`Langlands.BaseChange.isSigmaLift_normComp_of_scalar` compares two admissible local
representations on one-dimensional complex spaces. The lower representation acts by
`χ ∘ det` and the upper representation by `χ ∘ N ∘ det` for the scalar norm of a cyclic
algebra over a nonarchimedean local field. The identity intertwiner gives `IsSigmaLift`
with constant one. The theorem allows independent universes for the field, the algebra
and both representation spaces.

On a one-dimensional space, the integrated action of a test is scalar multiplication by
the integral of the test times the character. The proof puts the space in complex
coordinates, applies `Hecke.integratedAction_dual`, then takes the trace. Smoothness
makes the scalar character locally constant because its fibres are fibres of the orbit
map of a nonzero vector. The weighted functions are therefore Schwartz–Bruhat tests.

The algebra norm is invariant under the cyclic automorphism, which gives the identity
intertwiner. The two weights agree on norm-associated matrices by
`IsNormAssociated.norm_determinant_units_eq`. Thus `AreConcordant.mul_characters` gives
concordance for the weighted tests, and `concordantIntegrableIntegralEquality` identifies
their integrals for every pair of Haar measures. This is the determinant-twist argument
for the distributional definition of a σ-lift in Henniart–Lemaire (2011), II.2.7,
applied to one-dimensional actions. The case `n = 1` supplies the local comparison
for norm pullback on `GL₁`.
