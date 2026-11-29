# Local charts and cofinite level changes for restricted products

In a restricted product of spaces \(R_i\) with levels \(A_i\),
the box given by \(x_i\in U_i\) for all \(i\) is open if each \(U_i\)
is open and \(A_i\subseteq U_i\) outside a finite set. On each
principal-filter stage of the topology, only finitely many of these
conditions restrict the coordinates. If \(U_i\subseteq A_i\)
outside a finite set, the coordinate box has the product topology
on the \(U_i\), via `coordinateBoxHomeomorph`.

Cofinitely equal levels yield a homeomorphism by the componentwise
identity maps. For restricted products of topological groups one
can replace the finitely many nonopen levels by full groups and
then apply the topological-group result for open levels.
If each coordinate group is locally compact and the levels are
both compact and open outside a finite set, the restricted product
is also locally compact. This allows finitely many archimedean or
ramified places to have their usual topology with unconstrained
coordinates.

These constructions implement the restricted product of local
groups in Kazhdan and Patterson, *Metaplectic forms*, §0.2,
printed pp. 49–50 (PDF pp. 16–17), using the principal-chart
and inductive-limit description in `Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
