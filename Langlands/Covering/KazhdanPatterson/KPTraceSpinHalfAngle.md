# The spin coefficient in dimension two

For a real invertible two by two matrix \(x\) of positive determinant let
\(L\) be the sum of its singular values divided by \(\sqrt{\det x}\), and
let \(T\) be its trace divided by the same factor. The auxiliary function
`spinHalfAngle` is
\[
  \sqrt{\frac{L+T}{2L}}.
\]
It describes the spin coefficient of a principal lift when \(T>-2\).

Write \(x=UP\) with \(U\) a rotation and \(P\) positive definite. The two
diagonal entries of \(U\) coincide, and its off-diagonal entries are
opposite. Matrix multiplication shows that the normalized trace and skew
entry of \(x\) equal the first row of \(U\) multiplied by
\(\mathrm{tr}(P)/\sqrt{\det x}\). This factor is positive and hence equals
the length of that pair, namely \(L\). Thus
\(\det(1+U)=2+2T/L\). Applying the Clifford spin trace formula gives
`RealSpinCover.coefficient_sq_two` for every lift over \(x\).

`RealSpinCover.coefficient_principal` chooses the sign for any
`PolarSection`. For \(T>-2\) the straight path from the identity stays in
the principal polar domain by `KPArchPolarConjugation`. The squared
coefficient stays strictly positive there. Continuity and the value one
at the identity select the positive square root throughout the path.
