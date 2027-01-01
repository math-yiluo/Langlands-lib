# Distribution support and a local annihilating power

`distributionSupportPower` proves `DistributionSupportPower` by passing to the
graph of a smooth real function $p$. The argument uses the finite-order result
`exists_order_annihilate_flat_on_slice` on a product with one real coordinate.

Fix $x$ in the support inside the open domain. Take a compactly supported
smooth function $w$ in the domain equal to one on a ball about $x$. Define a
distribution on the product by
$$
S(a)=T\bigl(y\mapsto w(y)a(y,p(y))\bigr).
$$
`graphTest` gives the continuous linear pullback used here, by applying
`compactWeightedTestPullback` on each fixed compact support. If the support of
$a$ avoids $t=0$, the support of its weighted pullback misses the support of
$T$, by the assumption on $p$ and the support of $w$. Thus $S$ vanishes on
such tests, also after restriction to real tests.

Fix a real bump $b$ equal to one near zero. On the product of a closed ball
about $x$ with the closed support ball of $b$, choose a jet order $m$ from the
slice theorem for $S$ on real tests. For any real test $a$ supported on the
first ball, the test
$$
(y,t)\longmapsto t^{m+1}a(y)b(t)
$$
has all derivatives of orders through $m$ zero at every $(y,0)$. This follows
by induction on the power, using the product estimate for iterated derivatives
in `power_flat`. Applying $S$ therefore gives zero. Shrink the neighborhood of
$x$ so that both $w$ and $b\circ p$ equal one there, using $p(x)=0$. The
identity becomes $T(p^{m+1}a)=0$ for real tests supported in that neighborhood.
The multiplier is continuous linear by `multiplyTestCLM`, so
`isVanishingOn_complexDistributionRealTests_iff` gives the same identity on
complex tests by taking real and imaginary parts.
