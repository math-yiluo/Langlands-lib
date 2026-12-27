# Compact characters and the graded local factors

The split principal series calculation for AGIKMS v3, Theorem 1.8.1, uses the normalizing factors of §1.7 and the rank-one reduction of §§2.1–2.3 and §2.6. In the model of [ArchimedeanSplitGallery](ArchimedeanSplitGallery.md) the spectral parameter accounts for the radial part, and the remaining character in each wall spectrum has exponent zero. This leads to the following criterion for the graded transport used in [ArchimedeanRayTransport](ArchimedeanRayTransport.md).

A `CompactCoordinate` records a Levi element for the real sign test or a family of Levi elements indexed by the complex units of norm one. The type imposes no further relations on these elements. `CompactGrade` requires a singleton spectrum at grade one, arising from a character of exponent zero. The inducing functional $\omega$ must be an eigenfunctional at the indicated elements, with eigenvalues $(-1)^p$ in the real case and $x^m$ in the complex case. Here $p$ is the parity and $m$ is the integer weight.

`SplitWall.compactGrade` takes these elements from the diagonal of the inner split chart. On $-1$ and on the circle, the character formulas reduce to the indicated powers. Passing to the ambient Levi by `refinementZeroLeviEquiv` cancels the inverse map in the refined representation. `WeylLift.compactGrade` then maps the elements back to the original Levi, where the transported representation acts through the lift's Levi map. `RealizedAt.compactGrade` and `SplitWalls.compactGrades` apply this to any given direction by [ArchimedeanSplitTrace](ArchimedeanSplitTrace.md). `SplitWalls.coordinates` chooses one witness in each direction to form `CompactCoordinates`. Its values away from the roots are immaterial.

`CompactCoordinate.Matches` requires the second coordinate to be the image of the first under a map $\gamma$ of the Levi, allowing inversion of the parameter on the circle. Assume $\omega\ne 0$ and a map $A$ satisfies
\[
 A(\sigma(\gamma(m))v)=\sigma(m)A(v),\qquad \omega(A(v))=\omega(v).
\]
Apply the first equality to a vector on which $\omega$ is nonzero, evaluate by $\omega$ and cancel its value. This identifies the two eigenvalues. The two real signs distinguish the parities. For the circle, `weight_eq` shows that distinct integers $m,n$ give distinct powers by evaluating their quotient at $\exp(i\pi/(m-n))$. Inverting the circle changes the sign of the weight, preserving its absolute value.

The real Tate factor depends on parity and exponent, and the complex Tate factor depends on absolute weight and exponent. `CompactGrade.grades_eq` therefore obtains equality of the lists of grade numbers and regular local $L$-functions. `CompactCoordinates.gradedTransport` applies this on every positive direction mapped into the root arrangement. Matching the chosen coordinates is a separate hypothesis. The argument supplies no identification of the additive characters or measures in the epsilon factors.
