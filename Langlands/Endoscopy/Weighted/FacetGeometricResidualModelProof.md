# A smooth model bounding the split rank of a descended geometric grading

`Facet.geometricResidualModel` proves `GeometricResidualModelStatement`
under its chart, position, normalization and residue characteristic
hypotheses. For each geometric grading and each descent as in that
statement it produces a smooth model \(\mathcal G\) of the chart group
over the integers of \(F\) satisfying
\[
  \operatorname{splitRank}((L.C)^\circ)
    \leq \operatorname{splitRank}(\mathcal G_{\mathsf k_F}).
\]
Here \(\mathsf k_F\) denotes the residue field of \(F\).

The proof applies `geometricResidualModel_of_parameters` from
`FacetGeometricResidualModelReduction`. The three inputs to that argument
are supplied as follows.

* `IntegralModel.geometricReduction` applies to the origin sections whose
  shifted generic points are fixed by inertia. It chooses a smooth ground
  model containing these points and compares the origin reduction and
  geometric reduction on that model. Each reduction maps the kernel of
  the other to elements of residue-characteristic power order.
* `GroupScheme.frobeniusSplitRank` gives the finite-field rank bound.
  For any split torus in the connected descended group, the comparison
  produces a subgroup of geometric special-fibre points mapping onto
  the geometric points of the torus. The map is Frobenius equivariant
  and its kernel consists of elements of residue-characteristic power
  order. The same model works for every such torus.
* `OriginFibre.tameParameters` gives the parameters for each shifted
  fibre using the characteristic and rank bounds, realization, position
  and shift. It applies to arbitrary fibres, so it applies in particular
  to the nonempty inertia-stable ones used for averaging. The resulting
  inertia-fixed lifts give the surjectivity needed for the torus comparison.

Taking the supremum over the split tori yields the stated inequality.
