# A finite covering by parabolic cells with realized targets

`Langlands.Endoscopy.Weighted.Facet.cellCovering` proves
`CellCoveringStatement` by applying `cellCovering_of_normalizer` from
`FacetCellCoveringReduction` to two results about the same maximal split
torus, chosen using specialness at \(v_0\).

For each rational point \(g\), `normalizerDecomposition` gives an integral
normalizer element \(n\) with \(g \in Q(F)nG_v\).
`normalizerCarryingStatement` then gives an integral \(n'\) with
\(n^{-1}n' \in G_v\), so \(Q(F)n'G_v = Q(F)nG_v\). The element \(n'\)
in the first chart and its image in the outer chart carry \(v\) to a
common position \(w\). Every depth admissible for \(t\) at \(v\) remains
admissible for \(t\) at \(w\). The reduction uses `Chart.Carries.gradeMap`
and `Chart.Carries.gradedMotion` in each chart to build the target and
prove that \(n'\) realizes it.

Finally, `Inherited.Parabolic.exists_finite_cells` takes a finite subcover
of the compact group of integral points \(K_0\) by these open cells.
Since \(G(F) = Q(F)K_0\) and each cell is stable under left multiplication
by \(Q(F)\), the same finite family covers all rational points.
