# The common multiplier character

Let \(F/k\) be finite and \(E/F\) separable quadratic. The norm-multiplier
group scheme has a character to \(\mathbf G_m\) given on each point
\((z,c)\) by \((z,c)\mapsto c\).
`restrictedNormMultiplierCharacter` constructs it from this natural
projection on points. The existing norm-multiplier point equivalence
supplies the coordinates. Extension of coefficients sends \(c\) to its
image in the new coefficient ring, which gives naturality.

`restrictedNormMultiplierHom_comp_character` proves that composing the
norm-multiplier homomorphism with this character recovers the similitude
multiplier. The proof compares both maps on every test scheme, using
`restrictedNormMultiplierHom_points` and the point formula for the
similitude multiplier.

For a second-kind involution of a finite-dimensional simple
\(\mathbb Q\)-algebra, `rationalNormMultiplierCharacter` specializes
the construction to the torus defined using the fixed center. The two
composition theorems identify its pullback with the multiplier for both
the original involution and its hermitian twist.
