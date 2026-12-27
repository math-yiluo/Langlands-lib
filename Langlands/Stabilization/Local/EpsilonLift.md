# Integrable representatives of the finite-place epsilon class

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4, construct the epsilon class. In X.7.3, pp. 1232–1233,
(8), they bound its finite-place traces using cuspidality, fixed types
and the restriction on central characters. `EpsilonLift.Statement` gives
a separate sufficient condition for applying an absolute convergence
argument that requires an integrable representative on the group.

## Hypotheses

Let $q$ be `Twisted.epsilon C B f` on the nonarchimedean Levi chart
$M$ over a field of characteristic zero. Let $A$ be its twist-fixed split
component and $E$ a set of admissible unitary twisted representations
with traces descending to orbital classes. Assume the height group is
countable and that its quotient by the heights of $A(F)$ is finite
(`FiniteHeights`). Assume $q$ is cuspidal on regular points of proper
Levis and its height coefficients for the traces of $E$ are rapidly
decreasing in the sense of `Schwartz.IsSchwartzClass`.

For each compact open subgroup $K$, `space A K` is the span of the
$A(F)$-translates of compact $K$-biinvariant tests with zero normalized
orbital values on the indicated proper Levi points. `Detects A E` asks
for a finite subset of $E$ acting by unitary scalars on $A(F)$, depending
on $K$. On elements of this span supported at any single height, vanishing
of those traces must imply vanishing of the compact orbital class.
This is an extra separation hypothesis. Finiteness of the contributing
traces in the global spectrum alone does not assert it.

## Conclusion

Assume `EpsilonBound.Statement` for summability and
`HeightChart.AlmostCompactStatement` for common levels and reconstruction.
Then $q$ has an almost compact representative $g$ with
$\int_{M(F)} |g(x)|\,dx < \infty$ in the rational chart, for the chosen
standard Haar measure. The criterion allows a change of representative
on each height while preserving all regular orbital values. It makes no
integrability claim for arbitrary representatives.
