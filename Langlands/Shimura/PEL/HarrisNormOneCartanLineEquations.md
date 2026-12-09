# Ordinary differential equations for Harris Cartan character profiles

Fix a regular diagonalization of a norm-one point and a regular
character function of a tempered representation with the specified
central character. The Cartan character profile multiplies the
character on the translated centralizer slice by the product of the
Vandermonde determinants at the real places.
`HarrisNormOneCartanLineEquationsStatement` asserts that in every real
direction there is a monic constant-coefficient ordinary differential
equation for the profile along the affine lines in that direction.
It holds at each regular parameter of each such line.

The Vandermonde product formula identifies the germ of the profile
with the product of the coordinate-germ determinants and the
character germ. Apply `harrisNormOneCharacterDirectionalEquations`
to this germ and `smoothCartesianGermAffineLine` to its restriction
to the affine line.
