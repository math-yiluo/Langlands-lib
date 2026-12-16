# Isomorphisms and composites of closed immersions and immersions on affine tests

`Langlands.AffineImmersionCompStatement` is a proposition at universes `u`
(the test algebras) and `v` (the values of the functors). This file states it
and does not prove it.

It quantifies over a commutative ring $k$ and functors $F, F', F''$ from
commutative $k$-algebras to `Type v`, and asserts three facts about the
predicates `Langlands.IsClosedImmersionOnAffines` and
`Langlands.IsImmersionOnAffines`:

1. every isomorphism $\alpha : F' \to F$ is a closed immersion on affine
   tests;
2. if $\alpha : F'' \to F'$ and $\beta : F' \to F$ are closed immersions on
   affine tests, so is $\alpha \gg \beta$;
3. if $\alpha : F'' \to F'$ is an immersion on affine tests and
   $\beta : F' \to F$ is a closed immersion on affine tests, then
   $\alpha \gg \beta$ is an immersion on affine tests.

## Mathematical content

For an isomorphism take the zero ideal. For a composite and a point
$x \in F(A)$, let $I$ be the ideal attached to $x$ by $\beta$. The image of
$x$ in $F(A/I)$ comes from a unique $x' \in F'(A/I)$, and a map
$f : A \to B$ sends $x$ into the image of $\beta$ exactly when it factors
through $A/I$. The ideal (and set) attached to $x'$ by $\alpha$ in $A/I$,
pulled back to $A$, then serve for $\alpha \gg \beta$. Geometrically: a
closed subscheme of a closed subscheme is closed, and an open subscheme of a
closed subscheme is locally closed.

The composite of two immersions is not included: on affine tests it would
require gluing over a non-affine locally closed subscheme.

## Source

These facts are used to compose the comparison maps between affine
Grassmannians in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §3.1, p. 39 and §3.3, pp. 41–42: the
Grassmannian of a group on the disc maps to that of a general linear group,
which is identified with a functor of lattices.
