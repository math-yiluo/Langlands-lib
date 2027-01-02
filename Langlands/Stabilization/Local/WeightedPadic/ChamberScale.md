# Bounds and shifts of products of phase polynomials

The auxiliary function `ChamberScalar.scale` is the product $q_P$ of
polynomials in the specified lattice phases for roots in $P$. It has a
finite Laurent expansion and is continuous on the real torus. A
`TorusUnit` has pole-free reciprocal by interchanging its numerator and
denominator, and is bounded by compactness. Thus if $q_P^2 b$ is such a
unit and $\|J\|^2\le C|b|$, the scaled operator $q_P J$ is bounded. More precisely, if
$|q_P^2 b|\le M$, the bound is $\sqrt{CM}$.

`RationalChambers.scale_shift` gives the shift law for $1/q_P$.
When the lattice vector maps to $c$ times the restricted root, its
phase $z$ changes to $z\exp(ict)$, where $t$ is the shift evaluated on
that root. The corresponding ratio is $d(z)/d(z\exp(ict))$, defined by
field division. At $t=0$ the denominator is nonzero, so the ratio is
differentiable there and equals one. The reciprocal identity uses only
nonvanishing at the original point and therefore holds for every shift
with Lean's convention for inversion at zero.
