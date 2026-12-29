# Barred rows in the full derived cover

This module combines the torus normalization of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, with the twist decomposition of §§5.3–5.4 and the inverse parameter in the comparison of §6.3.

`TwistPresentation.StandardFaces` takes a face bijection and a class bijection at each face. It requires standard stabilizer measures on the comparison rows at nonzero faces and a vertex chart for each matched class there, for every choice of covering heights. These are geometric hypotheses. No vertex chart is needed on a face with zero determinant.

`StandardFaces.identifies` also assumes a unit multiplier in the presentation, matching determinants, matching factors at contributing faces and a common positive covering unit mass \(m\) for this twist. It identifies the descent rows with the comparison rows after multiplying their stabilizer measures by \(m\). Indeed, for any normalized system of covering measures, `NormalizedAt.face_mass` gives mass one after division by \(m\). The scaled comparison stabilizers have the same property. The cell Levi is reductive, so the Haar measure on its rational points is right invariant. The local field topology gives Hausdorffness and second countability there. `matchedCoordinates` now compares the two quotient measures using the vertex charts.

For `FullTransfer.BarredFaces`, `StandardCharts` uses the face equivalence from `spaces` and the class equivalence from the ordinary origin and inverse dual labels. Under neutral conjugacy, `scaled` applies the preceding result to the combined presentation. Its coefficient already includes the multiplier. The face factor comparison comes from `BarredFaces.factor`, and `combined_mass` supplies \(m_y\) at twist \(y\).

For a finite class type, `contribution` sums the refined fibres and applies the reciprocal scaling of quotient integrals. With these data at every surviving twist, `FullTransfer.transferred_standard` proves

\[
  \mathrm{transferred}=\left(\frac1n\sum_y m_y^{-1}\right)
      \mathrm{ordinary}.
\]

The denominator counts twists. The component weights within each fibre are retained by `average_classContribution` and `fibres`.
