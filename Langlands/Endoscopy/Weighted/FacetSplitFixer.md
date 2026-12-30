# Descending a bounded point stabilizer

Let \(F\) be the ground field, \(l\) an intermediate field embedded in
\(K=F^{\mathrm{sep}}\) by \(j\), and \(C\) a normalized chart realizing
the transport. Write \(j_*\) for `lieAlongEmbedding` in
`FacetTameSplitFullLattice`. It identifies the Lie algebra of the
base change over \(l\) with the Lie algebra evaluated on \(l\), then
extends the coefficients by \(j\).

`lieAlongEmbedding_adjoint` proves that for \(g\in G(F)\) the action of
\(g_l\) on this source intertwines with that of \(g_K\) on the target.
The projection of the pullback section of \(g\) is its composite with the
base map. This identifies the coefficient point of \(g_l\). Naturality
of the adjoint representation and the fact that \(j\) is an \(F\)-map
then give the assertion.

At a position \(v\), `Chart.fixes_iff_alongEmbedding` tests membership
of \(g\) in the full fixer by height zero and preservation in both
directions of the split bounds on the vectors \(j_*Y\) at every rational
depth. One direction restricts the geometric test. For the converse,
take \(Y\) to be the extension of a rational vector. The composite
extension is the ordinary geometric extension, so `fixesRational` from
`FacetFixesRationalProof` applies under the given rank and prime bounds.

The predicate `Chart.SplitLatticesAt` records the comparison in the
conclusion of `facetTameSplitFixedPoint_of_fullLattice`, independently
of how the point was obtained. At a point \(y\) in the building over
\(l\) and with depth multiplier \(e\), it means that

\[
  C.\mathrm{splitBound}(v,d,j_*Y)
    \quad\Longleftrightarrow\quad
  Y\in\mathfrak g(l)_{y,ed}
\]

for all rational \(d\) and all vectors over \(l\).

Now let \(\iota\) be a tame building embedding with nonzero ramification
index \(e\). Assume the comparison at \(y=\iota z\) for a point \(z\)
of the ground-field building.
`Chart.fixes_iff_of_splitLattices` identifies the full fixer with the
bounded stabilizer of \(z\). For the forward implication, each rational
depth \(q\) over \(l\) occurs as \(e(q/e)\), so the preceding test and
adjoint equivariance show that \(g_l\iota z\) and \(\iota z\) have the
same lattices at every rational depth. The point separation theorem
`kpLatticePoint` identifies these two points. Equivariance and
injectivity of \(\iota\) imply \(gz=z\). Conversely \(gz=z\) implies
stabilization of all the indicated lattices by equivariance, giving the
test on \(j_*Y\). The height condition is exactly membership in the
common norm kernel in `ValuationBuildingData.mem_compactStabilizer`.

This argument adapts the point separation calculation of `FacetKPAssembly`.
It requires no comparison of the Moy–Prasad Lie lattices at \(z\) with
those at \(\iota z\).
