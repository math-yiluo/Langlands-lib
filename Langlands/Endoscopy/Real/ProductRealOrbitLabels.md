# Real classes in the charted part of a geometric orbit

Fix a complex elliptic chart $E$ with real plane signs $z$ and circle coordinates $a$ in chamber order. `RotationOrbit` consists of real orthogonal elements admitting a real signed plane chart in which their complex extensions are rotations geometrically conjugate to $R_E(a)$ under the complex special orthogonal group. A `RotationMark` of sign $r$ uses exactly the prescribed list $a$ in a chart of signs $r$ whose complex embedding is stably conjugate to $E$ as a marked torus.

If the denominator of `coords a` is nonzero, `rotationClassEquiv` identifies the quotient of `RotationOrbit` by real special orthogonal conjugacy with the sign assignments having as many positive planes as $z$. Thus `card_rotationClasses` gives

$$
  \binom{m+1}{\operatorname{positivePlanes}(z)}.
$$

The condition that the real elements admit plane charts is part of the definition of the set being counted.

The proof has three steps.

1. A mark determines membership in the orbit. Real special orthogonal conjugation carries a mark to a mark of the same signs by transporting the chart. The determinant of the complexified transition is one by restriction to real vectors. Every sign list of the specified size occurs by `realEllipticSignature` and `realEllipticStable.range`.
2. Given a point of `RotationOrbit`, `soConjugate_iff_planeChange` supplies a signed move of determinant one including the chart transition. Pull the target signs back along its permutation. They have the required positive count. Choose a chart of these signs with the original complex orientation. The same move from this chart still has determinant one and now preserves plane signs. `real_conjugate_iff_planeMatch` gives a real conjugator that transports this new mark to the specified point.
3. Two marked points are real conjugate exactly for equal signs. Indeed, a move fixing the list $a$ fixes each plane index by injectivity of the traces, so the real matching criterion forces equal signs. Conversely, equal signs give a real chart transition, and stability of the two embeddings relative to $E$ gives its determinant one. This proves that the map on the quotient is well defined and bijective. Sending a sign list to its positive subset gives the binomial count, using all planes as in the subset argument of `EllipticSum.card_assignments` with the last plane also free.
