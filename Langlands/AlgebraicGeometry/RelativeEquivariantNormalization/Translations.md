# Parameterized translations and their graph automorphisms

`RelativeLift.Translations U Z` records bijections on the points of $Z$
parametrized by points of $U$, natural in the test scheme over $X$. This
internal construction separates the existence of a lifted family of
translations from the group law required for a lifted action.

`shearHom` sends $(u,z)$ to $(u,F(u,z))$. On points the first projection
recovers $u$, and bijectivity in the second coordinate gives bijectivity on
the product. Yoneda then gives an automorphism. Conversely `ofShear` takes
an automorphism fixing the first projection and evaluates the second
projection on pairs. Cancellation proves injectivity, and a preimage under
the automorphism already has the required first coordinate, giving
surjectivity.

Restriction of the parameter and composition of translations act pointwise.
`ofAction` uses the inverse group element to prove bijectivity. In the other
direction `action` only requires multiplicativity. At the identity the
translation is idempotent, hence the identity by injectivity. Naturality
identifies the value at the two universal projections with the desired
morphism on all points, so `schemeActionOfPointLaws` supplies a scheme action.
