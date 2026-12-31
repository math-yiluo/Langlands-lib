# Preservation of geometric Lie bounds

`Langlands.Endoscopy.Weighted.Facet.anisotropicChartBounds` proves
`AnisotropicChartBoundsStatement`. Under its chart, rank and residue
characteristic hypotheses, every $g\in G(F)$ preserves the split bounds
at every position $v$ of the transport and every rational depth $d$.

The proof supplies the lattice comparison required by
`anisotropicChartBounds_of_tameSplit`. First `facetTameSplitField` gives a
finite tame Galois extension $l/F$ over which the chart is rational.
For this extension `facetTameSplitPoint` gives a Galois-fixed point $z$
in the reduced building over $l$. Writing $e$ for the ramification index,
the comparison at $z$ identifies the split bound on a rational vector
$X$ with membership of $X_l$ in the Lie lattice at depth $ed$.
`facetTameSplitLattice_of_fieldPoint` combines these two results.

The reduction uses the vanishing of all roots on invariant directions
and the maximal split torus in the chart to show that the reduced building
over $F$ has just one point. Tame descent therefore makes $z$ fixed by
$G(F)$. Adjoint equivariance of the Lie filtration gives preservation
on rational vectors, with the reverse implication obtained using $g^{-1}$.
The criterion `Chart.preservesSplitBounds_iff_rational` then gives
\[
  \operatorname{Ad}(g)X\in L_{v,d}\quad\Longleftrightarrow\quad X\in L_{v,d}
\]
for every $X\in\mathfrak g(F^{\mathrm{sep}})$, where $L_{v,d}$ is
`Chart.splitBound v d`.
