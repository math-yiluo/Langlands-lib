# Normalizing ordinary source rows on exponential charts

In the exponential pullback of transfer used for the character comparison in AGIKMS Appendix D.3–D.4, the group transfer factor and the Lie algebra kernel identity have to use compatible weights. `OrdinarySourceChartStatement` isolates this step for ordinary endoscopy.

Work over a nonarchimedean local field of characteristic zero, with an ultrametric algebraic closure and continuous inclusion. Fix an ordinary context on connected reductive groups $G,S,H$ and its group factor data $B$. Assume existence on prescribed diagrams and independence of choices for the relative Lie values (`RelativeWellDefined`), and the toral auxiliary condition `B.AuxiliaryOn` on every diagram. The Lie data $D$ satisfy `OrdinaryGeometry` and the ordinary kernel comparison for $P,Q$ with the same additive character, with `P.IsKernel`. Assume also an absolute function $\Delta$ satisfying `B.Absolute`, namely nonvanishing on matching pairs, invariance there under rational conjugations and the prescribed ratios.

There is a single nonzero $a\in\mathbb C$ such that replacing $D.\Delta$ by $aD.\Delta$ gives data $E$ with unchanged rows, image relation, geometry and kernel comparison. The new data are homogeneous under square dilations. For every sufficiently small row $y$, every exponential $h$ of $y$, every exponential chart $e$ for $G$ and every `GroupRow` at $h$, the chart condition `SourceAt` holds. In detail, the row representatives $g_b$ cover exactly the matching group orbits and have prescribed weights $\Delta(h,g_b)D_H(h)$ by `GroupRow`. For $x$ in the chart, $E.\mathrm{image}(y,x)$ holds precisely when $e(x)$ is rationally conjugate to some $g_b$. For each such representative its weight satisfies

$$
\Delta(h,g_b)D_H(h)=E.\Delta(y,x)D_G(g_b),
$$

where the group discriminants are `twistedDiscriminantFactor` for conjugation. A nonempty representative family implies that there exists a Lie image of $y$, which need not be in the chart. The rescaling calibrates the Lie data to the supplied group factor. It does not determine the scalar in the weak intertwining relation.
