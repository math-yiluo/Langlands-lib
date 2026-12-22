# A bound from compact coefficients and the central sum of squares

The compact part of `signedSquares` in `AdaptedFrame` gives the operator
`compactSquares` on smooth vectors, the sum of \(d\pi(X_i)^2\) over
\(i\in J\). This sign convention gives
\[
   \text{ellipticVector} = 1 - d\pi(\text{signedSquares})
                                  - 2\,\text{compactSquares}.
\]
`compactSquares_eq_of_signed` expands the enveloping action on generators.
If the first operator on the left has eigenvalue \(s\) on \(y\) and the
central signed sum acts there by \(a\), the compact sum acts on \(y\)
by \((1-a-s)/2\).

The finite-dimensional subspace \(B\) of functions on \(K\) is modeled on
`HeckeData.Bound.coeff`. `AdaptedFrame.exists_compactSpectrum` bounds the
possible compact eigenvalues by a finite set depending only on the frame
and \(B\). It applies whenever the smooth eigenvector \(y\) and a vector
\(w\) have nonzero pairing and the function
\[
   p_y(k)=\langle\pi(k^{-1})y,w\rangle
\]
lies in \(B\). It is uniform in the representation.

For each compact direction choose a curve \(c(t)\) in \(K\) with the given
tangent at the identity. Extend evaluation of the derivative at zero
linearly from differentiable scalar functions to all scalar functions of
the real variable. Applying this functional to \(t\mapsto p(c(t)^{-1}k)\)
defines an endomorphism of all functions on \(K\). The chain rule on
smooth vectors identifies its value on \(p_y\) with \(p_{d\pi(X_i)y}\).
Thus the sum of the squares of these endomorphisms has eigenvector \(p_y\)
with eigenvalue the complex conjugate of the compact eigenvalue. Only
genuine derivatives enter this calculation. Eigenvectors for distinct
eigenvalues are linearly independent, so only finitely many can be
detected in \(B\), even if the endomorphisms do not preserve \(B\).

Finally `AdaptedFrame.exists_ellipticBound` assumes \(s\) is real with
\(s\ge 1\) and \(\Re a\ge -C\). For each possible compact eigenvalue
\(z\) it gives \(|s| \le 1+C-2\Re z\), hence a common upper bound.
It leaves the lower bound on the real part of the central scalar as a
hypothesis.
