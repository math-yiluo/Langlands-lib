# A disk bound in terms of distances to denominator roots

`RationalCircleStatement` is an elementary complex analysis input for the
circle method of `ChamberCircleStatement` in the estimates of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I,
V.1.2, pp. 470–471. In that application the real line parametrizes a ray
of imaginary displacements. One can take values in the space of operators
on a compact type, with the operator norm.

Let $V$ be a complex normed space and $f:\mathbb R\to V$ satisfy
$\|f(t)\|\le1$ everywhere. `HasAxisDenominator f p` means that there are
$n$ nonreal complex numbers $p_i$ given by the list $p$ and coefficients
$a_0,\ldots,a_n$ in $V$ with
\[
  \prod_i(t-p_i)\, f(t)=\sum_{j=0}^n t^j a_j
\]
on the whole line. Repeated roots count with multiplicity, and cancellations
are allowed. Suppose $r>0$ and
\[
  2r\sum_i |p_i|^{-1}\le1.
\]
Then there exists a function on the complex plane agreeing with $f$ on the
real line, analytic at every point of $|z|\le r$, with norm at most $e^2$
throughout this disk. There is no dependence of this constant on $V$ or
$n$. The empty list allows all positive radii.

The estimate is derived here by moving the real line to a circle and
reflecting denominator factors before applying the maximum modulus principle.
The rational presentation and the root-distance bound are hypotheses. Their
verification for normalized intertwining operators and the estimates for
separate scalar normalizing factors are outside this statement.
