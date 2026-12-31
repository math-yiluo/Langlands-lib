# Topology for analytic descent of the geometric norm

The geometric norm in Mœglin–Waldspurger, vol. 1, I.5.7, p. 134, is described
on tori over the algebraic closure. The following analytic facts allow one to
pass from such a description to continuous complex parameters.

For an `RCLike` field $F$, an embedding of its algebraic closure into the
complex numbers that is continuous on $F$ is surjective. Its restriction to
the real numbers is the standard inclusion by continuity. The algebraic
closure supplies a square root of $-1$, so the image also contains $i$.
`TwistedTrace.Embedding.field` pulls back the complex norm, and `homeo`
identifies the resulting space with $\mathbb C$. In particular closed balls
are compact. Applying the embedding coordinatewise to the paired
characteristic data of `TorusCharacteristic` preserves properness on an
embedded split torus, since characteristic coefficients commute with scalar
extension.

`GeometricNorm.quotient` shows that a morphism between affine groups of
finite type over a proper normed field that is surjective on rational points
induces a quotient map on these points. It uses the open mapping theorem for
locally compact groups, with second countability from finite coordinates.

`GeometricNorm.extend` considers a quotient map $q:T\to U$ and a proper map
$f:U\to X$ with $X$ normal. A continuous complex tuple on $T$ constant on the
fibers of $f\circ q$ descends to a continuous tuple on the range of $f$,
because the restriction of the codomain of $f$ to its image is a closed
surjection. The range is closed, so Tietze extension gives a continuous tuple
on all of $X$. Its values outside the range need not be unique.
