# General position for the two limits in descent

`InductionSpecializationLaws` concerns the second calculation of the limit in Mœglin–Waldspurger, volume 1, II.1.7, pp. 201–203, including (9)–(11). The first two assertions justify the use of general parameters in this calculation over a non-archimedean local field of characteristic zero.

1. For a finite list $S$ of nonzero characters of a split torus, there are an integral cocharacter $m$ and a sequence of units $u_k\to1$ such that, for **every** point $z$, the sequence with coordinates $z_i u_k^{m_i}$ tends to $z$ within `generalParameters` for $S$. The index after which the sequence avoids the walls may depend on $z$.
2. For every point perturbation chart, the neighborhood filter along its directions is nontrivial at every torus point, including on the walls.
3. `InductionInterval.SpecializationCharts` implies `InductionInterval.Specializes`. In particular the general parameters support the required individual coefficient limits and the common test assertion for every intermediate Levi, simultaneously for all points of the given finite expansion. This supplies the specialization hypothesis of `InducedDescentLaws`. The geometric expansion and the two chart comparisons remain hypotheses.
