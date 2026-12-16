# Local inputs to regular spherical descent

`similitudeRegularDescentInputs` proves `SimilitudeRegularDescentInputs D`
for any unramified similitude datum of positive rank over a characteristic-zero
nonarchimedean local field in universe zero. Both split and field coefficient
algebras are allowed.

The proof forms the conjunction in `SimilitudeGlobalComparison` from six
theorems applied to the same datum. `unramifiedSimilitudeRegularClassDescription`
gives the parametrizations and finite representative families for the
ordinary and twisted fibres. On the regular elliptic locus,
`unramifiedSimilitudeEllipticNormCriterion` detects norms in the cocentre,
and `unramifiedSimilitudeRegularNonNormVanishing` supplies the character
and vanishing assertions off norms.

For a standard Levi, `unramifiedSimilitudeConstantTermDescent` and
`unramifiedSimilitudeTwistedConstantTermDescent` compare the orbital integrals
with those of the normalized constant terms. For a Levi norm pair of elements,
both use the relative discriminant at the base element. Finally,
`unramifiedSimilitudeNormPairConstantTerm` shows that the two constant terms
of a spherical norm pair satisfy the Levi level and Satake conditions.
Together these are the local hypotheses used by `SimilitudeRegularSphericalDescent`
besides matching at regular elliptic norms.
