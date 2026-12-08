# Lipschitz bounds for unitary polynomials

`UnitaryPolynomialLipschitzStatement` bounds the Lipschitz constant of a degree-at-most-\(N\)
polynomial on \(U(n)\) by \(C_n(1+N)^2\) times its supremum norm. The distance is the
matrix operator norm of the difference, for the Euclidean norm on \(\mathbb C^n\).
The coordinates are the entries and their conjugates, as in `UnitaryConvolutionDegree`.

The proof uses the phase analogue of the plane-rotation argument in
`OrthogonalPolynomialLipschitz`. If \(x\) and \(y\) are close, the inverse function theorem
for the matrix exponential gives a skew-Hermitian logarithm \(X\) of \(x^{-1}y\) with
\(\|X\| \le 2\|y-x\|\). The spectral theorem applied to \(-iX\) writes the exponential
as a unitary conjugate of a diagonal phase matrix. The absolute value of each phase
parameter is bounded by \(\|X\|\).

Varying a single diagonal phase makes every coordinate a trigonometric polynomial of
degree at most one. The restriction of a degree-at-most-\(N\) polynomial therefore has
frequency at most \(N\). The derivative estimate in `TrigonometricDerivativeBound` controls
the change along that phase. Summing the changes over the diagonal gives the local estimate.
For pairs outside the logarithm neighborhood, twice the supremum norm bounds the difference.
