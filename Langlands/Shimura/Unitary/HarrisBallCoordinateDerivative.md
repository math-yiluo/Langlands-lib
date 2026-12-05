# Uniform derivatives of the ball coordinates and Levi factors

The derivatives take values in the algebra of complex continuous functions
on the closed unit ball, with the supremum norm. Let \(a(t)\) be a real
curve of matrices preserving the Hermitian form of signature \((r,1)\).
Assume \(a(0)=I\) and its entries have derivatives at zero given by the
blocks \(X=\left(\begin{smallmatrix}\alpha&\beta\\\gamma&\delta\end{smallmatrix}\right)\).

`ballAffineCoordinate` evaluates a row of a matrix on \((z,1)\).
Finite sums give its derivative with respect to the matrix curve. The
last coordinate has no zeros on the closed ball, so it is a unit in the
continuous function algebra. Inversion in this algebra has derivative
\(f\mapsto -f\) at the unit \(1\). The product rule gives
`hasDerivAt_ballClosedCoordinates_entry` with derivative
\[
\beta+\alpha z-z(\gamma z+\delta).
\]
Each entry of this column is `ballCoordinateTangent`.

The derivative of the Levi factor \(J(a(t),z)\) is block diagonal, with
blocks \(\alpha-z\gamma\) and \(\gamma z+\delta\). Its entries are
`ballLeviTangentEntry`. In the product in the upper block of \(J\), the
last-row entries in the first \(r\) columns vanish at \(t=0\), so only
their derivatives contribute.

Assume also that the entry derivatives of \(a(t)^{-1}\) at zero are
given by \(-X\). Then \(J(a(t),a(t)^{-1}\cdot z)\) has the same
derivative as \(J(a(t),z)\) at zero. Its upper block uses
\(a(t)\cdot(a(t)^{-1}\cdot z)=z\). Multiplicativity of the scalar
denominator identifies its last entry with the reciprocal of the last
entry of \(J(a(t)^{-1},z)\), giving the asserted derivative by the
inversion rule. These identities use only the closed-ball fraction and
Levi factor formulas.
