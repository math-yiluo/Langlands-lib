# The common orbital test for Jordan classes

For the determinant-norm-one group $H$ and the centralizer $Z$ of the
standard Jordan block, `jordanOrbitalTest` evaluates
$$
  1_{\{z(\operatorname{translatedBase}(b,g))\le r\}}v(g)
$$
at a representative of $Zg$. Here $z$ is `splitHeight`.
`translatedHeight_jordanCentralizer` makes this independent of the
representative whenever $v$ is left $Z$-invariant. If nonzero values force
$x^{-1}J_a x$ into a fixed compact set, `eventually_jordan_window`
identifies this function pulled back to $H$ with the conjugation test cut
off on the rational quotient, for all sufficiently large $r$.

The ordinary test `ordinaryJordanTest` is invariant by the centralizer
identity. On the covering side, `kpTraceGood_splitCentre` carries goodness
of the rational lift down to the split center quotient. Every lift of an
element of $Z$ then commutes with that image, proving the invariance of
`coverConjugatorTest` for a good lift.

Given common compatible measures with finite rational centralizer volume,
`eventually_ordinaryJordanClass` and `eventually_coverJordanClass` give
integrability and the class period formulas by integration in stages. For
the covering test one uses the projection of its compact support. The last
two theorems sum these formulas over finite sets, using
`eventually_coverJordanPeriod_eq_good` for anti-genuine tests. In particular
the ordinary and covering formulas keep separate index sets and use the
same orbital measure, volume and height condition.
