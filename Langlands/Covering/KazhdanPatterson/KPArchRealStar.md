# The quadratic real star in polar coordinates

Fix a real place $v$ of $K$ and quadratic rank-two trace cover data with determinant twist $c$. `realProjection` composes the local projection with change of coefficients to $\mathbb R$. This is a surjective covering map. Indeed the local projection is locally homeomorphic and proper by finiteness of the kernel, and its fibers are finite. The real change of coefficients is a homeomorphism.

Let $x\in\mathrm{GL}_2(K)$ have nonzero trace and let $g$ be its real image. `real_star_lift` identifies the polar lift of $g^2$ with `kpTraceStarCoordinate` evaluated on `kpRankTwoTraceSigns`. For a regular semisimple square, `kpRankTwoTraceSigns_starFamily` gives compatibility with the rational splitting and finite stars.

The calculation combines three identities.

* The symbol $(-\det g,\operatorname{tr}g)_v$ is negative exactly when $\det g>0$ and $\operatorname{tr}g<0$.
* The determinant correction is $(-1)^c$ for negative determinant and one otherwise. Inversion fixes quadratic coefficients.
* By `KPArchDiagonalSquare` the squares of the diagonal section values at $-I$ and at the first-coordinate flip have respective real coefficients $-1$ and $(-1)^c$.

Thus the product of the two arithmetic corrections is precisely the factor in `PolarSection.lift_square_sign`. The real projection has the same central kernel as the local projection, so the formula applies to the raw section value over $x$.

`real_star_transfer` evaluates the transferred function on every conjugate of this coordinate. A correcting involution gives normalized trace strictly greater than $-2$ for the square. Conjugation preserves this bound and the determinant. Hence conjugation commutes with the polar lift here, and `PolarSection.transfer_lift` gives the scalar half-angle transfer on the projected conjugate.
