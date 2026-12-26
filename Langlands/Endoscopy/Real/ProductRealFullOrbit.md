# Real points of a strongly regular geometric rotation orbit

Fix $m+1$ signed real planes, a chart $e$ of signs $z$ and circle coordinates $a$ with nonzero type D denominator and at most one self-inverse coordinate. Consider the real isometries conjugate to the reference rotation over $\mathbb C$ by a determinant-one isometry. `rotationOrbit_eq_geometric` proves that this entire set equals the [charted rotation orbit](ProductRealOrbitLabels.md) for any complexification $E$ of $e$.

## Descent of a conjugator

`orthogonalConj` sends $g$ to the transformation $v\mapsto\overline{g\bar v}$. Since the bilinear form has real coefficients, this transformation is again an isometry. Its matrix has conjugate entries, so it preserves the determinant-one condition. An isometry extending a real isometry is fixed.

Let $g$ be a complex special orthogonal conjugator from the reference rotation to the given point. Conjugating the intertwining identity shows that $g^{-1}\bar g$ centralizes the reference rotation. The [strong regularity criterion](ProductRealStrongRotation.md) places this relative element in the rotation torus. Thus $g$ has a toral cocycle in $E$.

By [chart descent](ProductRealChartDescent.md), right multiplication by a rotation turns $g$ into the transition from $E$ to a complexification of a real chart $f$. The correction has determinant one and commutes with the source rotation. Thus $f$ has the required complex orientation and its rotation at the original coordinate list extends to the specified complex target. Uniqueness on real vectors gives `rotationMark_of_geometric`. The other inclusion of the sets follows directly from the definition of the charted orbit.

## Consequences

`realSOSetoid` restricts real special orthogonal conjugacy to any set of real isometries. On the full geometric orbit, `geometricRotationClassEquiv` now transports the sign classification to the quotient by this relation. The number of real classes is

$$
\binom{m+1}{\#\{i:z_i=1\}}.
$$

Under the frame and discrete matching hypotheses of [the singleton formula](ProductRealRotationValues.md), `Frame.rotationCharacterValues_eq_of_geometric` computes the oriented sum on all lifts of each real point of this geometric orbit. The value is the signed parity alternant divided by the denominator at $a$. The point needs no separate chart or regularity hypothesis. This statement concerns the frame comparison of character values and makes no packet identification.
