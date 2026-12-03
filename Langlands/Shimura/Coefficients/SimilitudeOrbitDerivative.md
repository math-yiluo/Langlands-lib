# Derivatives of similitude orbits

`hasDerivAt_pair_act_of_coordinateJet` differentiates a matrix coefficient
of an algebraic similitude representation along a real parameter curve.
The prescribed dual-number point supplies the derivatives of the
coordinate functions. Its action on the lifted coefficient vector
records the resulting derivative in the second dual-number component.
`dualNumberCoordinateMap` is the identity on the underlying ring and
intertwines the two scalar-action conventions appearing in the comparison.

On a pure tensor the orbit action specializes the universal
similitude action on \(1\otimes w\). Apply the coordinate jet identity
for regular functions to each tensor term of that universal vector.
Addition and complex scalar multiplication extend the calculation to
the whole complex coefficient space.

`coefficientTangentPoint` uses the image of the complexified Harris Lie
algebra in the coefficient base change. When the curve has the jet of
this point, `hasDerivAt_pair_coefficientRepresentation` identifies the
derivative with the canonical differential from `SimilitudeCoefficientModule`.
