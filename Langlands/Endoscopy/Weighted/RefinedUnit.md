# The simply connected refinement of the centralizer integral

Waldspurger, *Le lemme fondamental pondéré tordu*, §4.4, pp. 145–146,
passes from (3) to a sum in (4). `RefinedUnitStatement` states the integral
step with the common discriminant and component factors removed. These
factors multiply the entire sum. The left quotient convention evaluates
an orbit function at $d^{-1}X$. Here and below juxtaposition with a Lie
point denotes the action.

Write $D$ for the connected centralizer group of rational points, $H$ for
the points of its simply connected cover, $j:H\to D$ for the covering map,
$r:R\to D$ for the Levi map and $\pi:S\to R$ for the covering map over the
Levi. Write $T=D_X$. Assume $T\subseteq r(R)$, that $r^{-1}T$ stabilizes
$X_0$ and equals its full stabilizer, and $\pi(S)=r^{-1}(j(H))$.
`RefinedUnit.doubleCosets` proves that the images $a_c$ of the transporters
for `SCOrbitIndex π X₀` give exactly one representative per double coset in
$T\backslash r(R)/(r(R)\cap j(H))$. Indeed $r(b)$ belongs to the coset
of $a_c$ exactly when $b^{-1}X_0$ belongs to the $\pi(S)$-orbit represented
by $c$. The proof uses the transporter chosen by `scOrbitTransporter` and
the defining equivalence of the quotient. Extending the decomposition to
$D$ uses normality of the covering image and `GeneratesModuloCover`.

For $y_c=\operatorname{pr}(a_c^{-1}X)$, equivariance for $H$ and injectivity
on the $D$-orbit suffice to identify $H_{y_c}$ with the inverse image of
$a_c^{-1}Ta_c$. This is `RefinedUnit.chartStabilizer`. Assume the two unit
tests agree under projection on this orbit. The ambient character is trivial
on the covering image after inclusion into the twisted problem's group,
and the weight is invariant on the left by the included Levi. On the chart
$h\mapsto a_c j(h)$, `RefinedUnit.onChart` evaluates the restricted integrand
by quotient induction. The character contributes exactly $\omega(e(a_c))$
where $e$ includes $D$ into the ambient group. The remaining weight at $h$
is $v(e(j(h)))$.

The statement takes `CentralProjection.MatchedHaar` on each chart and
integrability of the restricted integrand as hypotheses. It asserts equality
of its integral with the sum of these character values times the weighted
orbital integrals at $y_c$ for the supplied quotient measures. It does not
construct the Haar data or prove the unit test comparison for Lie lattices.
