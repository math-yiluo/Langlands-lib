# Testing a grade of the Jacquet support filtration

This module isolates the properties of a row chart used in a limit of
intertwining integrals. The support filtration is the one in `ColumnGeometry`,
with the action on the induced pieces from `StableCut`.

* `grade_admissible` applies finite length of the normalized Jacquet functor
  and admissibility of finite-length Levi representations. Admissibility passes
  to the upper step by inclusion and to its grade by the surjective projection,
  using the compact open subgroup basis of the Levi.
* `gradeAt` evaluates a section in the induced piece at an ambient group element.
  `gradeAt_move` and `gradeAt_fixed` express the induced action pointwise by
  pulling back the argument by the inverse automorphism and acting on the
  value. This follows from the definition of the induced paired flag after
  identifying the target index with the partner.
* `Columns.supportVector` sends an original section in the upper support step
  to the grade by the Jacquet quotient followed by the graded projection.
  When its transform is also in that step at a fixed index,
  `supportVector_fixed` follows from the quotient-domain compatibility and
  `stableValue_mk`.

`Columns.RowIntegralChart` packages the data needed for the comparison. It
requires an equivariant chart from the induced piece to the induction with
stably sorted columns and a linear map from the Levi grade to the original
tensor space. Evaluation at one in these two models must agree after undoing
the tensor permutation. The translates of the linear map by the maximal
compact Levi must separate grade vectors. Finally the weak integral of
`orbitIntegrand` on an upper-step section at a compact row translate must be
the corresponding translated evaluation of its `supportVector`, multiplied by
one fixed nonzero scalar. These are hypotheses on the chart.

`test_separates` turns the vector separation hypothesis into scalar separation
using the smooth dual of the external tensor product. `at_compact` extends
the evaluation identity at one to compact row translates by equivariance.
All block determinant norms are one there, so the half modulus disappears.
