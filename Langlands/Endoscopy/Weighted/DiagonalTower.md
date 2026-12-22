# Successive root extensions of the affine line

For a diagonal chart \(D\) over a field \(K\), `DiagonalChart.projection`
is the ring map from \(K[T]\) to the coordinate ring sending \(T\) to
the parameter \(t\). For a finite family of equations and \(n>0\),
`finite_projection` and `injective_projection` show that this map is
finite and injective.

The proof uses the separate root variables of the defining equations.
Deleting equation \(i\) and its variable gives a chart with ring \(A\).
The original chart has ring
\[
  A[Z]/(Z^n-(a_i+b_i t^n)).
\]
`stepEquiv` constructs this isomorphism in both directions. It keeps
the parameter and all the other coordinates fixed and exchanges the
newly adjoined root with \(z_i\). The two universal properties show
that the maps are inverse. The map `forget` on rings corresponds to
the inclusion of \(A\) in this presentation.

The polynomial is monic, so each extension is finite. Its degree is
positive when \(A\) is nontrivial, and then the map from \(A\) is
injective. Both assertions follow by induction from the empty chart,
whose ring is \(K[T]\). At each step the injectivity already obtained
for the smaller chart ensures that its ring is nontrivial.
