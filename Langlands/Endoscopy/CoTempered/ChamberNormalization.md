# Removing the normalizing multipliers

The normalization of §1.7 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, pp. 25–26, multiplies the raw operator by $r^{-1}$.
`MainDiagram.ChamberNormalizationStatement` gives a way to recover both
raw operators in Step 3 of the proof of Theorem 6.5.1, pp. 115–116, from
families of normalized operators. It separates division by these scalars
from convergence of the intertwining integrals.

Take `X : StarFactors`, the self-dual measure on the base field, a common
pure grade $T$ and inversion fields $I$. Let $a$ and $b$ be the maximal
and refined multipliers of `StarNormalization`, respectively. Both are
meromorphic on $\mathbb C$. For the maximal map $M_s$ of a fiber and a
bottom map $B_s$, `Raw.unscale` takes the two maps
$$
  J_s=a(s)^{-1}M_s,\qquad J_{0,s}=b(s)^{-1}B_s.
$$
On a punctured neighborhood of each complex number the multipliers are
both nonzero, and this pair uniquely solves the two equations
$M_s=a(s)J_s$ and $B_s=b(s)J_{0,s}$. Thus wherever a convergent pair
satisfies these equations on such a neighborhood, it agrees there after
shrinking with `Raw.unscale`. No equality at a pole or zero is asserted.

Assume the two composites formed by applying $B_s$ after the left inclusion
and the right inclusion after $M_s$ have meromorphic coefficients in the
specified charts, continuous on a common punctured neighborhood of zero.
The analogous composites for the recovered pair satisfy the same condition
`Charts.RawRegular`, possibly on a smaller neighborhood. This implication
requires neither regularity of individual $L$-values at $1$ nor continuity
of a raw operator at zero.
