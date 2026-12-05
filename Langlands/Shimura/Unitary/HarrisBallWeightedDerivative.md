# Derivative of the weighted polynomial action

Let \(T\) be a Levi action with a fixed regular expression
\(T(A)=\sum_i q_i(A,A^{-1})T_i\) on the complex Levi. Let \(W\) be a
section weight with \(W(z)=T(\mathrm{ballLeviTrivialization}(z))\).
Consider a real curve \(a(t)\) of matrices preserving the Hermitian form.
It starts at the identity, and the entry derivatives of \(a(t)\) and
\(a(t)^{-1}\) at zero are \(X\) and \(-X\), respectively.

On a weighted polynomial \(p v\), the derivative of the induced action is
`ballWeightedPolynomialTangent`. Its pullback term applies
`ballPullbackTangent` for \(-X\) to \(p\) and leaves \(v\) fixed. Each
coefficient term multiplies \(p\) by `ballLeviEvaluationTangent` for
\(X\) and \(q_i\), and replaces \(v\) by \(T_i v\). The sum of the
coefficient operators evaluated at the identity is the identity on the
coefficient space.

The proof differentiates the products of scalar functions on the closed
ball in the supremum norm. The continuous linear maps that multiply by a
fixed vector and apply `ballWeightedToLp` give the derivative in invariant
\(L^2\). The weighted covariance identity identifies the resulting curve
with the orbit of the weighted polynomial. The derivative belongs to the
algebraic sum of the homogeneous degrees because each term is a weighted
polynomial.
