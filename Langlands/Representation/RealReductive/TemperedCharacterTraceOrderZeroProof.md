# The order-zero trace formula for tempered characters

`Langlands.RealReductive.temperedCharacterTraceOrderZero` proves
`TemperedCharacterTraceOrderZeroStatement` by applying
`temperedCharacterTraceOrderZeroReduction` to
`RealReductiveGroup.temperedCharacterWeightIntegrable` in the same
representation universe.

For an irreducible tempered representation $\tau$ as in the statement, the
weight estimate supplies $r\geq 0$ such that $\Theta\,\Xi(1+\sigma)^{-r}$
is integrable on $H={}^{0}G$. The order-zero seminorm at this $r$ bounds
$|f|$ by a constant times $\Xi(1+\sigma)^{-r}$, giving absolute convergence
on the character side. On the coefficient side the reduction uses the
$\Xi$ bound on $K$-finite coefficients and integrability of
$\Xi^2(1+\sigma)^{-s}$ for sufficiently large $s$.

The reduction uses the finite-dimensional span of the left $K$-translates of
$f$ to choose one finite orthonormal family $(v_i)$ of $K$-finite vectors
with $K$-stable span. This choice works throughout right convolution and
left $K$-invariant cutoff approximation. Passing from smooth compactly
supported tests to $f$ therefore gives
$$
  \int_H f(g)\Theta(g)\,d\mu(g)
   = \sum_i \int_H f(g)\langle v_i,\tau(g)v_i\rangle\,d\mu(g).
$$
This argument for continuous tests derives from the approximation and trace
formulas in Harish-Chandra, *Discrete series for semisimple Lie groups II*
(1966), Theorem 9 and its corollary and Theorem 10, pp. 51–53.
