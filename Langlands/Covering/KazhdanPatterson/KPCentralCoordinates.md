# Multiplicative coordinates for semisimple slices

`kpUnitChart s` is the homeomorphism $X\mapsto s(1+X)$ of a topological ring
for any unit $s$. Its inverse sends $Y$ to $s^{-1}Y-1$.

Let $A$ be a finite-dimensional semisimple algebra with its module topology
over a nonarchimedean local field $F$ of characteristic zero. Assume that
left multiplication by $s$ is semisimple. If $s$ is central,
`kpCentralChartMatch` gives a simultaneous normalized orbital match at all
regular $X$ between $X$ and $s(1+X)$ for the same measure on $A^\times$.
Either test may be prescribed. Regularity agrees because
`kpCentralDiscriminant` gives $\eta(s(1+X))=a\eta(X)$ for a fixed nonzero $a$.
The pullback of a test by the chart is multiplied by $\sqrt{|a|}$ to obtain
the test at $X$. The chart commutes with conjugation, and the stabilizers
agree. Transporting the quotient measure by the coset homeomorphism induced
by the identity preserves compatibility. Regular orbital convergence and the
pointwise formula for the pulled back test give the normalized equality. The
inverse chart and reciprocal scalar give the other direction.

For nonzero $A$, `kpUnitSliceMatch` applies this result inside $B=C_A(s)$,
where $s$ is central and its left action is a semisimple restriction. For any
fixed Haar measures on $A^\times$ and $B^\times$, either test can be prescribed
so that, for all $X$ sufficiently close to zero in $B$, regularity of $X$ in
$B$ agrees with regularity of $s(1+X)$ in $A$, and at these regular points
the normalized orbital integrals match via the inclusion of $B$ in $A$.
The proof composes the chart comparison with `kpSliceOrbitalMatch` by
`KPOrbitalMatchVia.trans`, using continuity of the chart at zero.
