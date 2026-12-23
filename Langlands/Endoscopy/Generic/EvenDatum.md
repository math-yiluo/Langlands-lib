# The pinned datum in rational coordinates

`EvenDatumStatement` identifies the matrix conditions used to construct
Whittaker test functions for the even special orthogonal group. This is
an internal step toward the generic packet comparison in AGIKMS,
Appendices D.1 and D.3. It uses the rational form
\(H^m\perp\langle 2,-2d\rangle\) and the character `MatrixModel.whittaker`
from `EvenOrthogonalMatrixModel`.

Over a nonarchimedean local field of characteristic zero, reordering the
axes by `Comparison.coordEquiv` gives a homeomorphic group isomorphism
`evenModel` from `evenPoints` to `MatrixModel.points`. The preimage
`evenUnipotent` of the pinned unipotent subgroup consists of the
matrices that agree with the identity wherever the column level is at
most the row level. Both middle axes have level \(m\). The opposite
subgroup `evenOpposite` consists of the matrices vanishing wherever the
column level exceeds the row level. Both subgroups are closed.

For a continuous unitary additive character \(\psi\) and a nonzero
scalar \(c\), the pullback `evenWhittaker` for the scaled character is
locally constant and has value
\[
  \psi\left(c\sum_{i=0}^{m-1}u_{\mathrm{left}(i),\mathrm{next}(i)}\right)
\]
in the complex units. The last adjacent position, when present, ends
at the first middle axis. This identifies the group coordinates
corresponding to the Lie algebra functional in `EvenShiftStatement`.
