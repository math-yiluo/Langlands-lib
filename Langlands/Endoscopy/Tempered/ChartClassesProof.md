# From intersections with a chart to measured rational classes

`chartClasses` proves [ChartClassesStatement](ChartClassesStatement.md).
It constructs the bijection in `ChartRows.Corresponds` from the
intersections of the two families of orbits with the chart.

## Matching the indices

The relation `Through` pairs a Lie point \(x\) with a group representative
\(y\) when some \(w,u\in G\) satisfy
\[
  e(t^2(u^{-1}\cdot x))=u^{-1}(w^{-1}yw)u
\]
with the argument in the source of \(e\). A conjugator \(v\) giving
the right hand side as \(v^{-1}yv\) yields \(w=vu^{-1}\).
The hypotheses on orbit unions and intersection with the chart give
a related index for each index on either side. In the group-to-Lie
direction, apply the inverse chart to a conjugate of \(y\) in the target.

Suppose two chart equations have group images \(u^{-1}yu\) and
\(v^{-1}pv\), with Lie arguments \(t^2(u^{-1}\cdot x)\) and
\(t^2(v^{-1}\cdot z)\). Apply the conjugacy criterion with transporter
\(u^{-1}gv\). Cancelling the common translates and the invertible
scalar \(t^2\) yields
\[
  g^{-1}yg=p\quad\Longleftrightarrow\quad g^{-1}\cdot x=z .
\]
For two indices related to a fixed group index, the moved group
representatives \(w^{-1}yw\) and \((w')^{-1}yw'\) are conjugate by
\(g=w^{-1}w'\). The displayed equivalence and separation identify
the Lie indices. For a fixed Lie index, use
\(g=1\) to identify the moved group representatives, then undo
their conjugations and use separation on the group. These facts make
the choice of a group index for each Lie index a bijection, including
when both rows are empty. For a matched pair the weight hypothesis
at \(v=wu\) gives \(T.\mathrm{factor}(\gamma,y)
=\mathrm{dilationRadius}(t)^d\,a\), where \(a\) is the Lie weight.

## Comparing the quotient measures

Use the same chart equation for both inputs to the transporter
equivalence. Since \(g\) fixes \(x\) exactly when \(g^{-1}\) does,
the stabilizer \(S\) of \(x\) equals the full centralizer
of \(w^{-1}yw\). Write \(C\) for the centralizer of \(y\).
`isCompatible_twistedQuotientConj` transports the quotient integration
formula supplied by `T.IsNormalized` along the maps
\[
   C \longrightarrow S,\quad c\longmapsto w^{-1}cw,
   \qquad C\backslash G \longrightarrow S\backslash G,\quad
   [g]\longmapsto [w^{-1}g].
\]
The ambient Haar measure stays fixed by left invariance.

The moved centralizer is closed, hence locally compact.
`HasLargestCompactOpenSubgroup.map_haar` identifies the transported
centralizer measure with the stabilizer measure in `OrbitTerm.UnitVolume`,
since both normalizations give mass one to the largest compact open
subgroup. Now the two quotient measures are compatible with the same
ambient and subgroup measures. `QuotientIntegration.IsCompatible.unique`
gives their equality. Substituting the subgroup equality also identifies
the quotient measurable spaces, giving exactly the equality with
`ChartRows.transported`.
