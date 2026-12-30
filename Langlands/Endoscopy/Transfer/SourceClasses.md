# Recovering source transversals from local norm comparison

`Exponential.SourceClassesStatement` concerns the source side of
`Exponential.Row` in ordinary transfer over a characteristic-zero
nonarchimedean local field. It uses the small universe of
`Tempered.OrdinaryCutoffStatement`. Its other two analytic inputs are
`Tempered.GeometricChartStatement` and `Tempered.SmallStableStatement`.
The Lie data satisfy `LieTrace.OrdinaryGeometry`, `LieTrace.OrdinaryFinite`,
the cutoff condition on the two `LieTrace` orbital families and
`Tempered.KernelRows.Homogeneous` for square dilation.

Fix the source chart $L$ and write $I_y=\{x:D.\mathrm{image}(y,x)\}$.
For an auxiliary row $p$, let $G_p$ denote the corresponding rational
matching locus `A.N.locus Y.E p.val`. The condition `OnSourceChart` asks
that $y$ exponentiate to the projection of $p$ and that
$$
 x\in I_y \quad\Longleftrightarrow\quad L(x)\in G_p
 \qquad (x\in L.U).
$$
The statement assumes that for all sufficiently small $y\in D.\mathrm{rows}$
with $I_y\cap L.U\ne\varnothing$, some row satisfies this condition.

* For every $y\in D.\mathrm{rows}$ and every $x\in I_y$, the whole fibre
  $I_y$ equals the rational points of the geometric adjoint orbit of $x$.
* For all sufficiently small such rows $y$, the whole fibre lies in $L.U$.
  For **any** $p$ satisfying `OnSourceChart` and the additional implication
  $G_p\ne\varnothing\Rightarrow I_y\ne\varnothing$, the whole group locus
  lies in $L.V$. Its given rational representatives are the exponentials of
  a Lie transversal with regular entries and nonzero Lie discriminant factors.
  Both transversals can be empty.

The first assertion uses square dilation and the geometric orbit description
of `NormData.locus_eq_geometric`. The second uses the cutoff and coverage
of small stable classes. The extra nonemptiness implication excludes group
matches invisible to the chart when the Lie fibre is empty. Identifying the
norm datum with the Lie diagrams on the chart, and identifying the chosen
measures and factors, remain separate comparisons.
