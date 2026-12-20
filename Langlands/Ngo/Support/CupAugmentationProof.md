# Proof of evaluation and degree-zero reconstruction

`cupAugmentation` proves `CupAugmentationStatement`. At the separably closed
point, pullback to itself is the identity. The point calculation in
`CupKunneth.point_bijective` therefore gives a ring equivalence from scalars
to the total cup ring. Compose pullback along $s$ with its inverse to get
$\varepsilon_s$. Naturality gives the splitting of scalars. Pullback preserves
degree, and the Hom groups between different shifts of the unit on the point
are trivial, so $\varepsilon_s$ kills all nonzero degrees.

For general $X$, use the fully faithful inclusion in the ambient derived
category of module objects. The isomorphism `CupAugmentation.unitIso` identifies
the image of the unit with the adic unit transported to module objects and put
in degree zero. Its shift by $i<0$ belongs to degrees at least $-i$, so
orthogonality for the standard t-structure proves negative vanishing.

For connected $X$, `CupAugmentation.endField` builds a ring isomorphism from
the ordinary endomorphism ring of the derived unit to the coefficient field.
Full faithfulness of the inclusion and of the single-object functor in degree
zero, `CupAugmentation.unitIso`, and the equivalence between adic sheaves and
module objects identify that endomorphism ring with the endomorphism ring of
the adic unit. `CupAugmentation.endFunctions` identifies the latter with the
ring of locally finite functions. The function of an endomorphism determines it,
and multiplication by a locally finite function gives the inverse construction.
Commutativity of functions accounts for the reversed order in endomorphism
multiplication. Connectedness makes every such function constant, giving a ring
isomorphism with the coefficient field.

Consequently the composite of the degree-zero inclusion with $\varepsilon_s$
is an injective ring homomorphism, since its domain is isomorphic to a field.
Every homogeneous degree-zero class and every scalar lies in the image of the
inclusion. The class and the scalar given by its evaluation have the same
evaluation, so they agree.
