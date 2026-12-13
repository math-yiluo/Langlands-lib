# Pointwise matching of normal derivatives on a rank-one wall

Let $U$ be open in a finite dimensional real vector space $Z$, let $V$ be
open in the real line with $0\in V$, and fix a locally finite Borel measure
$\mu$ on $Z$ positive on nonempty open sets. Use Lebesgue measure on $V$.
Suppose a complex distribution $S$ on $U\times V$ agrees off $q=0$ with a
density $\theta$ locally integrable throughout the box and satisfies

$$S(kRf+\Delta_C f)=\lambda S(f),\qquad R=4q\partial_q^2+2\partial_q.$$

Here $k$ is nonzero real, $\lambda$ complex and the tangential Laplacian uses
a nondegenerate real bilinear form $C$ on $Z$.
`HasRankOneWallFormula` for sign $s$ means there is a specified smooth
function $F_s$ on $Z\times\mathbb R$ with
$F_s(z,t)=t\theta(z,st^2)$ for $z\in U$ and $0<t<d$.
For two such formulas with $s=1,-1$ and $d>0$, `rankOneWallDerivative_eqOn`
proves equality on $U$ of their `rankOneWallDerivative`, the derivative
with respect to $t$ at zero. No equality of the values at zero is asserted.

This is a consequence of the weak radial equation. For each central test
$a$ the average of either formula against $a$ is smooth. To differentiate
at any given parameter, insert a compactly supported smooth bump in $t$
which equals one near that parameter. The resulting product is a test and
`iteratedFDeriv_productFiberIntegralTest_apply` moves its derivative inside
the integral. The same averages against $\Delta_C a$ give smooth expressions
for the other term of the normalized source. Bounded bumps in $q$ supported
on shrinking intervals in $V$ give the weak identities by
`rankOneWallAverage_equation`. Applying `deriv_eq_of_rankOneRadialWeak`
identifies the averages of the two first derivatives. Injectivity of the
map from locally integrable functions to distributions up to almost
everywhere equality and continuity give the pointwise conclusion.
