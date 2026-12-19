# Transport through the geometric equivalence

The argument for `LClassNormalizationStatement` uses the conventions and
sources in [`LClassNormalization`](LClassNormalization.md). It applies the
pair theorem `GLNormalization.normalization` and the geometric coordinate
results in `Endoscopy.Parameter`.

## Duals and factors

The forgetful map on native parameters is injective. Both the class of the
ordinary contragredient and `parameterDual` forget to the same dual pair,
so `localWDClass_dual_eq` identifies them. `factorsOnDuals` rewrites the
geometric pair of each dual input by this identity, and rewrites the tensor
input by tensor compatibility. The isomorphism on actual pairs underlying
`dualClass_tensorClass` identifies the dual of the tensor with the tensor of
the duals, giving both Euler identities. After the rewrite the epsilon
predicates coincide by definition. This argument retains the full monodromy
and is independent of any correspondence.

For `factorsOnL`, take the geometric system and base reciprocity supplied by
`FullFactorCompatibility`. Its geometric assertions specialize directly at
the two images. Apply the same assertions to the two dual parameters, and
for each self-dual measure take the polynomial and epsilon data at that
measure. The same tensor dual identity and the defining equation for
`parameterForget` of `parameterDual` give `ArtinFactorsAt`. This uses one
additive character throughout and leaves every base-field and common-closure
measure condition in the original predicates.

## Families and inverse maps

A rank-one parameter described by a scalar character is unique. Compose the
two given equivalences through the scalar representation and use injectivity
of `parameterForget`. For twists and contragredients the corresponding
uniqueness follows immediately on forgetting, and the determinant equality
rewrites the central action. These arguments give `operationsOnL` for either
normalization.

Compose the native bijections with `localWDClass` at each rank. Applying the
native family to both sides shows that the geometric coordinates of the new
inverse are exactly the native inverse (`localWDClass_recL`). The geometric
reciprocities appearing in the two specifications and the reciprocity square
agree by `LocalClassField.geometricWeilReciprocityUniqueness`. This permits
all the operations and factor assertions to be combined over the same
candidate. The formula for the Artin family is `localWDClass_dual_eq` under
the geometric family. Finally apply injectivity of the coordinate map to the
two inverse identities. They reduce to the inverse identities of `Comparison`
on native parameter classes.
