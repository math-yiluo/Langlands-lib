# Smooth extension from a regular side of a Cartan wall

For a function $\theta$ on the group, `weylWeightedValue` is
$|D(g)|^{1/2}\theta(g)$. This choice of weight uses no Cartan basis.

Let $b$ belong to a theta-stable Cartan subgroup and let $y$ map wall
coordinates $(z,t)$ linearly into its Lie algebra. Suppose that $b\exp y(z,t)$
is regular for all sufficiently small $(z,t)$ with $t>0$. On a full norm-one
slice of a group of inner type, `exists_smooth_weylWeightedValue_of_unitary`
proves that the weighted regular character of an irreducible unitary
representation, with trivial split character in the trace identity, agrees
there with a smooth function on the entire coordinate space. The agreement
is local and one-sided. No value of the character on the wall is prescribed.

Choose an interior point $a$ of a small open half-ball of regular parameters.
Use $g=b\exp y(a)$ as the new base point, with displacement $x(p)=y(p)-y(a)$.
Convexity keeps the segment from $a$ to $p$ inside the half-ball. Thus
`exists_analyticSpace_fullSliceCharacter` supplies one analytic function for
the translated Cartan numerator at all these displacements. By
`cartanSliceDenominator_eq_const_mul`, on a possibly smaller connected
half-ball the denominator differs from the positive square root of the
absolute discriminant by a nonzero constant. Dividing the analytic function
composed with $x$ by this constant gives the claimed smooth extension.
