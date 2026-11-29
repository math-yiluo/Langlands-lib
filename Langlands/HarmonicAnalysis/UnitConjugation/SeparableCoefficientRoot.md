# Continuous roots in nearby companion algebras

Let \(F\) be a complete nontrivially normed field, \(p\) a separable
polynomial over \(F\), and \(q_b\) the monic polynomial of positive degree
\(n\) with lower coefficients \(b\). `separableCoefficientRoot` shows
that a root of \(p\) in \(F[T]/(q_{b_0})\) extends to a continuous choice
of polynomial coefficients representing a root in each \(F[T]/(q_b)\)
for \(b\) in an open neighbourhood of \(b_0\).

The proof uses the power basis in each quotient. The companion matrix
\(M_b\) of multiplication by \(T\) depends continuously on \(b\). Its
first power-basis vector represents the identity. For a variable matrix
\(M\), write \(R(M,c)=\sum_i c_i M^i\). The proof applies the implicit
function theorem to \(p(R(M,c))e_0=0\), with \(M\) as the parameter. In
coefficient directions the variations of \(R\) commute with \(R\), so
the partial derivative at the initial companion is multiplication by
\(p'(R)\) on the coefficient vector. Separability makes this matrix
invertible. On specializing back to companion matrices, the equation
at \(e_0\) is the root equation in the quotient, because evaluation at
the identity recovers the element acting by multiplication.

This coefficient construction supplies a polynomial root on a
conjugation-invariant neighbourhood for semisimple descent. Its geometric
use is the semisimple slice in Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups* (AMS, 1999), Corollary 2.3,
printed pp. 14–15. The argument here uses the implicit function theorem
in companion coordinates.
