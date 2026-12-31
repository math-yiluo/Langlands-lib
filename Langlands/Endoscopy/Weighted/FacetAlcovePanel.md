# Detecting wall fixation on a common panel

The rank-one calculation for an alcove Hecke algebra uses a subgroup
containing the fixers of two adjacent alcoves. The following construction
is internal to the chart description of alcoves and lifts in
`FacetHeckeFormula`. It supplies a geometric subgroup test for that
calculation.

Suppose regular positions \(c,y\) have precisely one separating wall
\(H\). In a realizing chart with base position \(v_0\),
`Chart.Realizes.exists_panelSubgroup` produces a subgroup \(L\) containing
both pointwise alcove fixers. If \(g\) lifts an Iwahori–Weyl motion \(n\)
based at \(v_0\), then \(g\in L\) exactly when \(n\) fixes every point of
\(H\).

`Chart.panelFixer` defines \(L\) as the intersection of the point fixers
at all \(p\in H\) incident to both alcoves. The inclusions follow from
`Chart.alcoveFixer_le_fixer` in `FacetAlcoveClosure`. A motion fixing the
wall pointwise has every lift in this intersection by `Chart.carries_self_iff`.
In the other direction `Chart.Lifts.apply_eq_of_fixes` in
`FacetIwahoriMotion` gives fixation of each of these incident points by the
motion.

To see why these points suffice, choose \(x\in[c,y]\cap H\). Every wall
meeting \([c,y]\) separates its regular endpoints and so equals \(H\).
If \(p\in H\) and only \(H\) meets \([x,p]\), then \(p\) is incident to
both alcoves. Indeed a wall meeting \([p,c]\) must meet \([x,p]\) or
\([x,c]\), by the interval criterion for root values in
`FacetWallSeparation`. Thus it is \(H\), and its root equation holds only
at the initial endpoint of \([p,c]\) since \(c\notin H\). This last
incidence criterion is `Transport.inClosure_of_only_wall`. The same
argument applies to \(y\). In particular it applies with \(p=x\).

For arbitrary \(z\in H\), only finitely many walls meet \([x,z]\) by
`Chart.Realizes.finite_walls_segment`. Each of these other than \(H\)
misses \(x\). Continuity of its scalar root value along the rational
segment excludes it on a neighbourhood of parameter zero.
`small_wall_segment` intersects these finitely many neighbourhoods and
chooses \(s>0\) small enough that \(p=x+s(z-x)\) has the preceding
property. The motion fixes \(x\) and \(p\). Its affine formula on positions,
`Transport.iwahoriWeyl_affine`, then gives \(n(z)=z\) by cancellation of
the nonzero scalar \(s\).
