# Comparing orbit scales by shrinking rectangles

`HasOrbitBallVolume` compares a function $V(r)$ of product masses to the
masses of balls in a parameter chart. For small positive $r$, the chart
mass is finite and nonzero, and the quotient of $V(r)$ by this mass is a
scale realized by an orbit rectangle. The real values of $V(r)/r^n$ tend
to a specified coefficient $a$.

The rectangle mass formula with a fixed finite positive ambient covolume
implies uniqueness of the scale by cancellation. `exists_scale` uses this
uniqueness to obtain a single scale $s$ and the chart volume coefficient
$a/s$. If two parametrizations have the same image filter and first-order
norms in common coordinates, `HasBallImageVolume.transfer` identifies their
chart coefficients. For the same exponent and product coefficients $a,b$
with $b\ne 0$, `relative_scale` thus gives the first orbit scale as the second
scale times $a/b$.

`hasOrbitBallVolume_prod_subgroup` applies to products with a fixed subgroup
$C$ in the second ambient factor. If the stabilizer mass over $C$ is the
first stabilizer chart mass times $u$, the product coefficient is the product
of the two first-factor chart coefficients times $u$ and the mass of the
orbit image of $C$. The ambient chart measure incorporates the mass of $C$.
The proof uses `IsOrbitRectangle.hasScale_prod_subgroup`, the product formula
for measures, and multiplication of the two limits. This comparison is
derived from the rectangle identities and elementary volume limits.
