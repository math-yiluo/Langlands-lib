# Shifting the two-block contour with a common denominator

`HasRightQuotientContinuation f` means that some meromorphic continuation $H$
from a sufficiently far right half-plane has `HasRightQuotientGrowth`. In
particular, the growth estimates apply to an entire denominator $G$ and a
representative of $GH$ outside a discrete exceptional set. They do not
require a lower bound for $|G|$ along the imaginary axis.

Suppose also that `IsBoundedContourContinuation f M cond σ` holds. Then for
$a>\sigma$ and the block-swap weight $W$ from the smooth compactly supported
source and target with real target direction,
`IsBoundedContourContinuation.verticalLineIntegral_shift_of_quotient` gives
$$
 i\int_{\mathbb R} W(a+iy)f(a+iy)\,dy
 -i\int_{\mathbb R} W(iy)M(iy)\,dy
 =2\pi i W(1)N(1),
$$
where $N$ is the meromorphic normal form of $(z-1)M(z)$.

The proof uses `eq_on_halfplane_meromorphicEq` on a common half-plane to
transfer the product relation from $H$ to $M$ in every punctured germ.
`HasRightQuotientGrowth.linear_bound` then applies to $N$, analytic on the
closed right half-plane by the pole profile. It gives growth of degree at
most one on the strip. As in `GeneralLinearResidualBlockSwapBoundedContour`,
the integrals agree with those of the normal form on both lines. The result
follows by `verticalLineIntegral_shift_of_polynomialGrowth`. The existence of
the quotient continuation is a hypothesis here.
