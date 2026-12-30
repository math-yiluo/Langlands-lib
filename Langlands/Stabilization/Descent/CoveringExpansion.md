# Expanding the transfer factors on a regular row

MW VII.5.7(i)–(ii), p. 826, compares the twisted factor with the
descended factor times \(\delta_y\) and an exponential. In the
application to the simply connected cover in VII.5.9, pp. 831–832,
the perturbation disappears. `CoveringExpansionStatement` describes
the resulting coefficient calculation before forming a product over
places. It uses the finite matching rows of
[`CompositeRows`](../../Endoscopy/SimultaneousTransfer/CompositeRows.md).

Take an ambient matching \(A\) and a finite family \(C\) of composite
matchings on descents of the same source tests. Fix a filter of common
regular rows. For a row and a branch \(y\), write \(t\) for a term,
\(j_t\) for its local orbital index, \(x_t\) for its argument and
\(w_t\) for its other weights. The list may vary with the row.
The hypothesis `Coordinates` specifies two expansions, eventually
on the filter. The branch vector is
\[
  \sum_t w_t\Delta_y(x_t)e_{j_t},
\]
and the vector in the ambient source coordinates is
\[
  \sum_y\sum_t n_y^{-1} w_t \widetilde\Delta_y(x_t) K_y(j_t).
\]
Here \(K_y\) is the orbital descent kernel in `SumData`, \(n_y\)
represents the component index and \(e_j\) is a coordinate vector.
Labels can repeat, including within one branch.

Assume the germ comparison `DescentGerm.Law` and vanishing of the
linear perturbation on the chosen matching families near zero. Assume
`Controlled`, meaning that all arguments in a branch eventually lie
in each given set of its germ filter. The scalar of \(C\) at \(y\)
is required to be \(n_y^{-1}\delta_y\). Given `DescentGermStatement`
and orbital descent for \(C\), the ambient coefficient vector eventually
equals the sum of the substituted branch vectors with these scalars.
On every source test this gives the weighted sum of the local rows on
the descended tests.

This is a conditional step in the use of VII.5.7. It assumes the
transfer factor law, the two geometric expansions and orbital descent,
including their measure conventions. It does not establish their
existence for a given matching problem.
