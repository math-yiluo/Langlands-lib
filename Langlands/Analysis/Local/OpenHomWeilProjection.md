# Weil integration on the two sides of a kernel

`IsWeilProjection q J μG μD μJ` records a compatible measure on the left
quotient $J\backslash G$ and a measure-preserving homeomorphism to $D$
that sends $Jg$ to $q(g)$. For a continuous open surjection of second
countable locally compact Hausdorff groups with $G$ unimodular and $D$
abelian, `exists_isWeilProjection` supplies this data for $J=\ker q$ and
any prescribed Haar measures on $G$ and $D$. It uses the normalization of
`exists_isCompatible_ker_map_eq` and its quotient homeomorphism.

For an open subgroup $K$, the homeomorphism sends the image of $K$ to
$q(K)$. Thus the open subgroup formula for compatible measures gives
$\mu_G(K)=\mu_J(K\cap J)\mu_D(q(K))$.

For a nonnegative measurable $f$, `exists_lintegral_left` transports the
measurable quotient average to a measurable function $a$ on $D$ with
$a(q(g))=\int_J f(jg)\,d\mu_J(j)$ and $\int_D a=\int_G f$.
`exists_lintegral_right` applies this result to $f$ composed with inversion.
Inverting in $D$, $G$ and $J$ preserves their Haar measures by two-sided
invariance and gives the same formula with $f(gj)$. These consequences of
Weil integration allow separate choices of side for an ambient group and
a centralizer in the multiplier comparison for the products of Kottwitz
(1986, §4, pp. 249–250) and Clozel (1990, §6.1, pp. 282–285).
