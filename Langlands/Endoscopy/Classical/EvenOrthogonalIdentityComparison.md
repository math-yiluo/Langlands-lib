# Connected parabolics inside an even orthogonal group

For a finite extension \(K/\mathbf Q_p\), a unit \(d\in K^\times\), and \(m\ge 0\),
`ClassicalTits.Even.Identity.system` is the parabolic system on the determinant-one
subgroup of the full orthogonal group of the hyperbolic sum with binary plane
of parameter \(d\), in dimension \(2m+2\). The topological group isomorphism
`specialEquiv` identifies this subgroup with the special orthogonal matrix model.
Transport of `EvenOrthogonal.MatrixModel.rationalParabolics` gives `realization`
and hence `comparison` for the connected normalized comparison of AGIKMS,
Appendix C.1.

The intersection with the full flag parabolic is `specialParabolic`.
In its definition, `stableFlag` erases a final choice of isotropic completion
when the last cut is \(m\). The lemma `stable_stabilizer` proves equality
of the original and modified stabilizers in the connected group. With no
completion there is nothing to erase. A completion supplies a square root
of \(d\). For \(m>0\), the last cut belongs to the finite set of cuts and
selects both terminal nodes, so erasure preserves the node set. In the
split plane every connected flag stabilizer is the whole group.

The membership formula `mem_conjugate_iff` transports the stabilizer equality
through conjugation. It yields `parabolic_iff` for all subgroups and
`flag_maximal_iff` for each conjugate. By `maximal_iff`, maximal proper
parabolics are exactly the connected conjugates of the intersections indexed
by `MaximalFlag`. These flags consist of one common space of dimension
\(1\le k\le m\) with \(k=m\) excluded in the split case, or a single
split completion of dimension \(m+1\) with \(m>0\). In dimension two the
list is empty.

For a nonsplit common cut, `commonData` transports the rational Levi data to
the intersection itself. For a split node, `nodeData` does the same with
the chosen square root and each of the two terminal choices available.
The flags used here are fixed by `stableFlag`. The equalities `common_parts`
and `node_parts` identify the transported Levi and unipotent radical with
the corresponding parts of the intersection. `commonComparison` and
`nodeComparison` specialize the normalized formulas in these coordinates.
These constructions concern the connected subgroup alone.
