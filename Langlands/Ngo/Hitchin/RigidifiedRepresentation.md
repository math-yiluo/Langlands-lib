# The functor of framed torsors in a family

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §§4.5.6–7, pp. 62–63, considers the functor of torsors
trivialized at infinity on the open where the characteristic is regular
semisimple at that point. This file constructs the presheaf for a general
family of parameters and specifies what a smooth group scheme representing
it must provide. It does not prove existence of such a group scheme.

Let $X$ and $A$ be schemes over $B$, $C$ a scheme over $X$, $J$ a
commutative group scheme on $C$, $a:A\times_B X\to C$ a morphism over $X$,
and $x:A\to X$ a mark over $B$. For a test $T\to A$, `testParameter`
pulls $a$ back to $T\times_B X$. `rigidifiedFiber` is `rigidifiedPicard`
for that parameter and the pulled-back mark. Its objects are torsors under
the pullback of $J$ with a section over the mark. The induced map of
families makes a commutative square of marks by `testMark_natural`.
`rigidifiedRestrict` uses this square for restriction of torsors with
their framings. The framed identity and composition comparisons give the
functor laws after passing to isomorphism classes in `rigidifiedClasses`.

`RigidifiedRepresentation X J a x` consists of a smooth commutative group
scheme over $A$, an isomorphism from this presheaf to its functor of points,
and two compatibility requirements. First, between two framed objects
there is at most one isomorphism. Second, for every pair a contracted
product exists whose induced framing gives the product of the two points.
`point_product` proves this identity for every presentation of the
contracted product, using `FramedTorsor.productMap` on identity maps.

The classifying map `point` commutes with restriction and is surjective
on each test. Equality of points is equivalent to isomorphism of framed
torsors by injectivity of the representing bijection and exactness of
the isomorphism class quotient. Taking a representative over the identity
point gives `universal`. Naturality and the preceding criterion give a
framed isomorphism from its restriction at the classifying point to the
original object. It is unique by the first compatibility requirement.
