# Transfer against standard barred rows

This is a version of the covering and descent calculation of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146,
§§5.3–5.4 and §6.3. It records the scalar when the barred Lie rows use
mass one on the largest compact subgroups of the regular stabilizers.
The group side retains the original normalizations of the pinned
exponential positions and the ambient integral formulas.

For a surviving twist \(y\), let \(v_y\) be `twistRatio`. The theorem
`Transfer.transferred_standard` gives

\[
  \mathrm{transferred}
   =\left(\frac1n\sum_{y=1}^n v_y^{-1}\right)
     \mathrm{ordinary}.
\]

Its hypotheses include the surviving classes, the exponential positions
with transfer data, neutral conjugacy, and the barred face comparisons
with `StandardCharts`. The latter require the standard barred measures
and geometric vertex charts on contributing faces. The face comparisons
use `BarredFaces.classes` and `BarredFaces.factor`, including the inverse
dual parameter. They also require the specified comparison of lifts at
the ordinary origin.

The proof uses the shifted base point to obtain a label. The actual
normalized expansion at that label and `combined_mass` imply \(v_y>0\).
`scaleStabilizer` uses `LieSumData.Measures.divide` with \(v_y^{-1}\).
This multiplies every barred stabilizer measure by \(v_y\) and each
quotient measure by \(v_y^{-1}\). Dividing both sides' stabilizer
measures by \(v_y\) now yields standard measures, on the covering
side by `NormalizedAt.face_mass`. The vertex chart comparison gives
coordinates with the transported quotient measures. The resulting
identification keeps the face determinant and matches the class factors.

`StandardCharts.contribution` sums the group-class fibres of this
identification, including the original component indices. The reciprocal
scalar comes from `LieSumData.value_scale`. Interchanging the finite
sums and averaging over surviving twists proves the stated formula.
The calculation does not assume equality of the indices or of the
volumes at different twists. A comparison with an endoscopic expression
must account for the same scalar.
