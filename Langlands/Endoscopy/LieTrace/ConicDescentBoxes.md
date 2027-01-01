# Linear boxes for transverse descent

The chart in [ConicDescentChart](ConicDescentChart.md) gives product
factorization in nonlinear coordinates. `ConicDescent.boxes` transfers it
to linear coordinates for tests with controlled periods. This permits
both symmetry comparison and Fourier analysis with the original linear
pairing.

Write $T$ for the distribution on $P\times H$ and $D$ for the transverse
distribution. `Boxes F μ T D` says that for any test $K$ on $P$ and
$\varepsilon>0$ there is a bound $u>0$ such that

$$ T(K_b\otimes f)=\left(\int K_b\,d\mu\right) D(f),
\qquad K_b(p)=K(b^{-1}p), $$

whenever $0<|b|\le u$, $f$ is supported in the closed ball of radius $u$
and $f$ is constant on closed balls of radius $|b|\varepsilon$.

Let $Q$ be the isometry of the chart. Comparing $(p,y)$ with $(0,y)$
by the strict derivative estimate gives
$\|Q(p,y)-(p,y)\|\le\delta\|p\|$ near zero, with $\delta>0$ arbitrarily
small. Also $\|p\|\le\|Q(p,y)_1\|$ by comparing with $(0,Q(p,y)_2)$.
Let $C>0$ bound the support of $K$ and let $t>0$ be a radius on whose
balls $K$ is constant. Use $\delta=\min(t,\varepsilon)/C$. If the product
test is nonzero at the point or its image, then $\|p\|\le |b|C$ and both
points are in the required neighborhood for small enough $u$. Thus both
factors have the same value at these points. This proves the asserted
identity from chart factorization. The implication from density for $D$
to density for $T$ is retained.

For `Boxes.symmetry`, suppose $T$ scales by $c$ under pullback by
$(A,B)$ with $A$ linear and preserving $\mu$. Take the moving test to be
the unit ball indicator and use the comparison also for its pullback by
$A$. The common neighborhood depends on this pullback. For any pair of
transverse tests related by $B$ and supported in that neighborhood choose
$b$ sufficiently small for their periods. The two moving integrals are
equal and positive, so their cancellation gives covariance by $c$ for $D$.
