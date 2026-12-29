# Transport of the bounds up to a central direction

Let \(i:M\to C\) be the map of groups in a chart restriction. Suppose
\(m\) carries the subgroup bounds from \(v\) to \(w\), where the target
chart is conjugated by \(g\). Write \(E\) for the ambient chart conjugated
by \(i(g)\) and \(n=i(m)\). `SubsystemMotion.transported_displacement`
produces a direction \(c\) fixed by the target transport, vanishing on
the subsystem roots, such that the ambient bounds transported by \(n\)
are exactly those of \(E\) at \(w+c\).

Define \(H_d(X)\) by the source bound on \(\operatorname{Ad}(n^{-1})X\).
By equivariance of the differential of \(i\) and
`Chart.Restricts.splitBound_map_iff`, the pullback of \(H_d\) to the
subgroup is precisely its target bound. This gives the toral rule for
`Compatible` since the two charts share the whole torus. Its bracket
rule follows from `Lie.adjoint_lie` and `SubsystemMotion.splitBound_lie`.

Each root vector of \(E\) is fixed over the tame field, as is its inverse
image under the rational adjoint action. Apply `exists_depth` to the
inverse image to obtain \(q(a)\). The subgroup comparison gives
\(q(a)=w(a)\) on the subsystem. `Compatible.rootBound_iff` identifies
\(H_d\) with the bounds given by the offsets \(q\) in \(E\). Their
opposite-root and root-sum inequalities follow from the bracket rules.
The volume estimate `nonneg_sum` applies to
\(\operatorname{Ad}(i(g)^{-1}n)\) in the source chart, giving
\(\sum_a q(a)\geq0\).

The source position equations and `Chart.Realizes.position_iff` give
Galois stability, which passes to \(H_d\) because \(n\) is rational.
These are the hypotheses of `SubsystemMotion.exists_displacement` from
`FacetRootSlopes`. Evaluating its equality of bounds at
\(\operatorname{Ad}(n)X\) gives the asserted transport formula.
