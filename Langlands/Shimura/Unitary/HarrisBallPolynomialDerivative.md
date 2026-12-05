# Derivatives of scalar polynomials under the ball action

`hasDerivAt_mvPolynomial_aeval` gives the chain rule for a multivariate
polynomial in finitely many variables evaluated on differentiable curves in
a commutative normed algebra. The derivative is the sum of the evaluated
partial derivatives times the corresponding entry derivatives. The proof
uses polynomial induction on constants, sums and multiplication by a
variable.

Consider a real curve \(a(t)\) of matrices preserving the Hermitian form
of signature \((r,1)\). Assume \(a(0)=I\) and its entries have derivatives
at zero given by \(X\). Write \(c_X(z)=\beta+\alpha z-z(\gamma z+\delta)\)
for the fractional tangent, using the blocks \(\alpha,\beta,\gamma,\delta\)
of \(X\). The derivative in the supremum norm of \(z\mapsto p(a(t)\cdot z)\)
at zero is the evaluation of `ballPullbackTangent X p`, the polynomial
\(\sum_i (\partial_i p)c_{X,i}\). The entries of \(c_X\) and of the Levi
tangent are represented by `ballCoordinateTangentPolynomial` and
`ballLeviTangentPolynomialEntry`.

The arguments `ballClosedLeviEntries` on the closed ball evaluate to the
entries of \(J(a,a^{-1}\cdot z)\) and its inverse. The product identity for
the Levi cocycle identifies the inverse with \(J(a^{-1},z)\). If the
inverse matrix curve has entry derivatives given by \(-X\), the two sets
of entries differentiate to the Levi tangents for \(X\) and \(-X\).
Both sets have constant identity entries at zero. For a polynomial \(q\)
in these entries, `ballLeviEvaluationTangent` multiplies each partial
derivative evaluated at those identity entries by the corresponding
tangent polynomial and sums the products. Evaluating this polynomial on
the closed ball gives the derivative in the supremum norm.
