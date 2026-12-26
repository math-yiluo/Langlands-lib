# Proof of restriction to a K-Levi component

`kLeviCoords` proves `KLeviCoordsStatement`. This is the geometric
restriction used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, volume 1, I.3.5, p. 64, proof of (1).

First `parabolicSpaces` gives the translated chart on every test.
Monicity of the Levi inclusion and right cancellation make it injective.
On real points this is precisely `embedAt`. Equality in the ambient
disjoint union first identifies the indices and then the points by
injectivity in the common chart. The image formula follows by the unique
preimage assertion for that chart, and the two-sided action law with
arguments $g^{-1},x,g$ gives equivariance for twisted conjugation.

For `restrict_group`, `Matches` identifies the ranges of the two Levi
inclusions. Lift the corrected comparison of a test point through the
first inclusion. Monicity implies multiplicativity and naturality, and
the inverse range condition implies surjectivity. This constructs the
local group isomorphism on all tests over the algebraic closure.

By `matches_spaces` the corrected image of the second chart's origin
has a unique preimage $s$ in the first chart. Pull this equality back to
every test. Equivariance on the left gives the formula $e(x)s$ throughout
the space. Equivariance on the right then gives the intertwining equation
by chart injectivity. Monicity determines the group map pointwise and
evaluation at the identity determines the shift, giving uniqueness.
