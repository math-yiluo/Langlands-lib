# The Haar density in exponential coordinates at the identity

`IsExpLieAlgebra.exists_expHaarVolumeLimit` compares Haar mass of open
boxes in single-exponential coordinates with their coordinate
volume. The limit in a reference basis is positive. In a second
basis the limit is multiplied by the absolute determinant of the
linear map from its coordinates to the reference coordinates.
`IsExpLieAlgebra.exists_expHaarVolumeLimits` also gives the limit
for boxes in the ordered exponential coordinates of the reference
basis. Both charts give the same coefficient in that basis.

The local inverse of the transition from ordered products of
exponentials to log coordinates has identity derivative at the
origin. Compose it with the linear change from the second basis.
On sufficiently small boxes the composition is an injective smooth
map into the coordinates of the second kind. The Haar measure
identity for open sets and change of variables give the integral of
the second-kind density times the absolute Jacobian. This density
is continuous near zero. Averaging over shrinking cubes gives its
value at the origin, where the Jacobian is the determinant of the
linear basis change. Averaging the second-kind density directly
gives its value at the origin for the ordered exponential boxes.
