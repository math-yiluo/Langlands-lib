# Geometric orbits in the classical matrix models

`Langlands.Endoscopy.Tempered.ClassicalFibersStatement` compares a
fiber of each classical Lie algebra invariant with a matrix orbit over
an algebraically closed field \(K\) of characteristic zero. The ground
field \(F\) also has characteristic zero. The embedding into \(K\) is
specified in each comparison. Write \(X,Y,J\) for the images of the
two matrices and the relevant Gram matrix.

* For split symplectic and odd special orthogonal Lie algebras of rank
  \(n\), use the traces of powers \(2,4,\ldots,2n\). If the characteristic
  polynomial of \(X\) is separable, equality of the traces is equivalent
  to the existence of an invertible \(Q\) satisfying
  \(Q^tJQ=J\) and \(QX=YQ\), with \(\det Q=1\) in odd orthogonal type.
* For the even orthogonal model of dimension \(2m+2\), use
  `evenInvariant`, the first \(m\) even traces and the paired
  alternating sum for the matrix of the form times the operator.
  The characteristic polynomial of \(X\) may be separable or
  \(t^2p(t)\) for \(p\) separable with \(p(0)\ne0\). Equality of the
  invariants is equivalent to the existence of such an isometry \(Q\)
  of determinant one.
* For the unitary model with nonsquare parameter \(a\), fix an
  embedding of \(E=F[\sqrt a]\) into \(K\). Use half the field trace
  of the matrix trace in degrees \(1,\ldots,n\), with the odd powers
  multiplied by \(\sqrt a\) before tracing. For \(X\) of separable
  characteristic polynomial, equality of these invariants is equivalent
  to \(QX=YQ\) for some invertible \(Q\) over \(K\).

Only the first matrix is subject to the spectral condition. This
comparison is derived for the local character expansion in AGIKMS,
Appendix D.4, pp. 188–189. Identifying the indicated matrix actions
with actions of geometric points of group schemes is a separate step.
