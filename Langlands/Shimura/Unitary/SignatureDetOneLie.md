# The traceless signature Lie algebra

For the signature matrix \(J\), the adjoint \(A^\dagger=JA^*J\) conjugates the
trace by cyclicity and \(J^2=1\). The real Lie subalgebra `signatureDetOneLie`
consists of the matrices \(A^\dagger=-A\) and \(\operatorname{tr}A=0\).
The adjoint reverses multiplication, so the commutator of two skew-adjoint
matrices is skew-adjoint. The commutator also has trace zero.

The map `signatureDetOneLieComplexification` is a complex Lie algebra
equivalence from the extension of scalars of this real subalgebra to Mathlib's
`LieAlgebra.SpecialLinear.sl`. On an elementary tensor \(z\otimes X\) it sends
the tensor to \(zX\). The bracket formula on elementary tensors verifies that
the map preserves brackets, and additivity extends the equality to all tensors.

To see surjectivity, write \(P(A)=(A-A^\dagger)/2\). If \(A\) has trace zero, so
do \(P(A)\) and \(P(iA)\), and \(A=P(A)-iP(iA)\). For injectivity, express any
tensor as \(1\otimes X+i\otimes Y\) by using real and imaginary parts in
\(\mathbb C\). If \(X+iY=0\), applying \(P\) gives \(X=0\), since \(P\) fixes
skew-adjoint matrices and vanishes on \(iY\). It follows that \(Y=0\).

For a real direction \(X\) in the subalgebra, `signatureDetOneLieCurve` uses
`signatureDetOneExp` to form \(t\mapsto\exp(tX)\) in the determinant-one group.
`hasDerivAt_signatureDetOneLieCurve_matrix` proves that its underlying matrix
curve has real derivative \(X\) at zero.
