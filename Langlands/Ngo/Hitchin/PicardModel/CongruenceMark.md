# One closed mark for the whole integral base

Suppose the base $S$ is integral, quasi-compact and quasi-separated, $J$
and $K$ are affine over $S$, and $J$ is flat and locally of finite type.
Suppose $J\to K$ induces bijections on all tests mapping into a nonempty
open of $S$. `CongruenceLift.exists_mark` produces a closed subscheme of
$S$ avoiding the generic point for which unique lifting holds on all flat
tests.

Take a finite subcover of the affine cover. Each selected chart contains
a point, so it is integral and meets the given open. Choose a nonempty
principal open $D(r)$ inside that intersection and use `affine_lift` and
`AffineLifting.all` to mark $V(r^n)$ on the chart. Its scheme-theoretic
image in $S$ avoids the generic point. Indeed, the support is the closure
of its image, which is disjoint from the image of $D(r)$, an open
neighbourhood of that point.

Multiply the resulting finitely many kernel ideals. The support of a
product is the union of the supports, so the resulting mark still avoids
the generic point. Each local mark factors through it because the product
is contained in each factor. The conclusion follows from `of_charts`.
This construction allows extra support away from the locus where the
original map fails to be an isomorphism.
