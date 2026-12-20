# Change of coefficients for the affine Grassmannian

This construction gives the Grassmannian part of the base change in
Ngô §3.5.1. Let $k\to K$ be any homomorphism of commutative rings. Let
$G$ be a group scheme over $S$, and let $r$ and $s$ be maps to $S$ from
the power series discs over $k$ and $K$, respectively, where $s$ factors
through $r$ by the coefficient map. `DiscScalars.grassmannianIso`
identifies the affine Grassmannian of $s^*G$ with that of $r^*G$
precomposed by the forgetful functor from $K$-algebras to $k$-algebras.

For each $K$-algebra $A$ the two maps from the test disc to $S$ coincide.
`comparison` identifies the iterated pullbacks with the pullback along
this common map. `comparison_natural` proves compatibility with further
pullback by comparing the projections to the original group and the base.

`groupIso` specializes this comparison to the test disc. Changing the
acting group along this isomorphism keeps the underlying torsor space and
its frame. Changing back gives the original framed class. Compatibility
with pullback of torsors and the group comparison square make the
bijection `equiv` natural. This argument applies directly to framed fppf
torsors, including those without a chosen integral trivialization.
