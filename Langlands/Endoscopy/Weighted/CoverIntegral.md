# Evaluating the surviving integrals on the covering cells

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–147, passes from a group integral to the connected centralizer,
then to rational classes on the simply connected cover of its derived
group, and finally to the weighted Lie integrals for the Levi faces.
`CentralizerArrangement.CoverCells.Heights.Measures.ClassPoint` records
the inputs for one original representative $x$ of a surviving twist $y$.
The covering cells, their measures, the representatives $X_0$ and the
alignment of their labels with the double cosets are fixed in advance.

The inputs comprise the following data.

* The original `UnitData` realize the integral in the regular
  presentation. A topological group isomorphism identifies the ambient
  rational group with that presentation and matches the levels.
* The Lie vector $Y$ of the connected centralizer $D$ is topologically
  nilpotent and regular with full torus centralizer. The image of its
  stabilizer is the moved subgroup, with the specified pushforward of
  the subgroup measure. The group support, unit test, discriminant factor
  and weight have the indicated restrictions to $D(F)$.
* The Levi map $r$ is compatible with inclusion in the ambient group.
  The covering image is normal and killed by the character. The
  stabilizer lies in the Levi image and pulls back to the prescribed
  Levi stabilizer. The two covering images agree under inverse image,
  and the Levi generates modulo the cover in the sense of
  `GeneratesModuloCover`. `Lifts` compares the Lie points modulo the centre.
* For each double coset, `NormalizedHaar` is required for the centralizer
  quotient and the quotient at the chosen covering representative. This
  is the integral model and exponential compatibility condition of
  `CentralProjection.NormalizedHaar`, including the conjugation by the
  chosen transporter.

`ClassPoint.term` proves the conditional expansion for this class. The
embedding of $D(F)$ is closed and the inverse image of the level is
exactly the integral subgroup of its model, so it has Haar mass one.
The restricted character times the weight is locally constant and
`RegularTorus.integrable` supplies integrability. The projection from
`TorusModel.exists_projection` gives equivariance, injectivity on the
orbit and the lattice comparison. `chart_point` and `chart_discriminant`
apply at each transporter. `class_faces` supplies the parabolic data
with the correct weight on every chart. These facts construct the
`ClassDescent.IntegralData` used by `ClassIntegralStatement`.

`ClassPoint.expansion` combines the per-class equalities into
`ClassDescent.IntegralExpansion` with the original transporter character
and the same face coefficients and representative labels throughout.
Both results take `CellFaceStatement`, `ToralOrbitClosedStatement`,
`CoverLieProjectionStatement`, `ClassIntegralStatement` and the regular
presentation's comparison as hypotheses. The construction of the
`ClassPoint` inputs, including the measure normalization, is separate.
