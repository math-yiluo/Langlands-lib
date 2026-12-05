# Regular charts on complex points

`IsRegularChart` describes an open partial homeomorphism from the complex
points of a scheme to a complex normed space. Its inverse is a `RegularC2At`
family at every point of the chart target, and the forward map takes every
regular \(C^2\) family through the chart source to a \(C^2\) map near the
parameter in question. These conditions give \(C^2\) transition maps by
testing one chart on the inverse of the other. Restriction to an open subset
and composition with a \(C^2\) change of coordinates with \(C^2\) inverse
preserve both conditions.

The usual point chart `PointChart` gives an open partial homeomorphism via
`toOpenPartialHomeomorph`. The proof of `PointChart.isRegularChart` uses the
regular family of inverse coordinate points and the differentiability of
the coordinates along regular families from [`PointCharts`](PointCharts.md).

Two lemmas support the construction of coordinates adapted to a morphism.

- `fderiv_eq_zero_of_formallyUnramified` applies the evaluation derivation
  from [`EvaluationDerivation`](EvaluationDerivation.md) to a differentiable
  family of algebra points. If it vanishes on the image of a formally
  unramified ring homomorphism \(A\to B\), the Leibniz rule makes it an
  \(A\)-derivation. The module of Kähler differentials of \(B\) over \(A\)
  vanishes, so the derivation vanishes on \(B\).
- `exists_openPartialHomeomorph_of_contDiffOn` applies Mathlib's \(C^2\)
  inverse function theorem at a point with invertible derivative. It
  restricts the source to the given open set and to the open locus where
  the derivative is invertible. The differentiability theorem for the
  inverse of an open partial homeomorphism then gives a \(C^2\) inverse
  on the whole target of the restriction.
