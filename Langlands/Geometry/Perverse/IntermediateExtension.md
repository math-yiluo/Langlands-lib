# Intermediate extension as an image

Let $J:C\to D$ be a functor of abelian categories with adjunctions
$L\dashv J\dashv R$. Assume the unit of the first adjunction and the
counit of the second are invertible. The example of interest is open
restriction on the middle perverse hearts.

`IntermediateExtensionStatement` asks for a functor $I:D\to C$ and an
objectwise epimorphism $L\to I$ followed by an objectwise monomorphism
$I\to R$. Their composite is the canonical comparison. Indeed, applying
$J$ and composing with the unit and counit gives the identity, which
determines the comparison by adjunction. In abelian categories this
factorization describes its image.

`IsIntermediateExtension` requires $JI\simeq 1$ and full faithfulness of
$I$. Its values satisfy `NoBoundary`, meaning all maps to and from
objects killed by $J$ vanish. These functors $J$ are exact by the two
adjunctions. Consequently this condition excludes precisely nonzero
subobjects and quotients killed by $J$, by taking images of maps.
Conversely an object $X$ satisfying the condition is isomorphic to
$I(JX)$. The functor $I$ preserves simple objects. An object with
nonzero restriction is simple exactly when it satisfies `NoBoundary`
and its restriction is simple.

This is the abelian argument of Beilinson, Bernstein and Deligne,
*Faisceaux pervers* (1982), 1.4.21–22 and 1.4.25–26, printed pp. 53–55.
The formulation uses the kernel of $J$ directly, as in 1.4.17.1,
and treats the simple objects with nonzero restriction. It does not
require a choice of a category for the closed complement.
