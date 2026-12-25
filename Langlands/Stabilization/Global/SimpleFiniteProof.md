# Lifting fixed auxiliary tests through a simple finite coordinate

The theorem `simpleFinite` proves `SimpleFiniteStatement`. It applies
the single-coordinate argument of `SimpleCoordinate` to the geometric
transfer of `Langlands.Endoscopy.SimultaneousTransfer.GeometricTransfer`.
All the local comparison and descent hypotheses in the statement are
retained.

The target incidence theorem gives the geometry used in `SimpleLeviStatement`.
Together with `SimpleGeometry` at the chosen coordinate this supplies
the restriction conditions. The geometric transfer gives the comparison
with an extended transfer, the source grading, and lifting on proper
pieces. Its image theorem also gives surjectivity on the cuspidal
target. Applying `SimpleCoordinateStatement` now identifies the projected
range with the fixed subspace.

Suppose the auxiliary test \(g\) satisfies `FixedAuxiliary`. At any point
\(q\) choose a lift \(p\) through the given symmetry. The transformation
law for \(g\) equates its value at \(q\) with the formula for the transformed
test at that point. Hence the tests coincide and the induced symmetry on
the quotient fixes the class of \(g\). The range identity gives a source
class above it. Choose a representative \(f\) and evaluate on each
regular row. The defining identity for transfer identifies the row of
\(f\) with the stable orbital integral of \(g\).

Finally, given a target slice test, apply the preceding construction to
its auxiliary image. Surjectivity on source tests allows the representative
to be realized on the source slice. Applying the common linear map on
rows to the resulting equality gives `OrbitalPair.Lifts`, including any
restriction of indices or measure changes encoded by that map.
