# Index functions and their orbital integrals

`indexFunction` proves `IndexFunctionStatement` by introducing the connected
real-points hypothesis and applying `indexFunctionReduction`.
`hermitianEllipticRegular` supplies an elliptic regular element whenever the
Hermitian grading is inhabited. The other inputs are the trace identity for
the index measure, the existence of test functions with the index traces and
prescribed support, and the orbital-integral theorem for test functions with
the traces of a central measure on \(K\).

The reduction gives the vanishing at nonelliptic regular elements. At an
elliptic regular \(k \in K\), it cancels the determinant on \(\mathfrak p^+\)
from the regularized orbital-integral identity, leaving the determinant on
\(\mathfrak p^-\) and the coefficient character at \(k^{-1}\).

The index trace comes from Labesse, *Pseudo-coefficients très cuspidaux et
K-théorie*, Math. Ann. 291 (1991), Propositions 4 and 5, printed p. 611.
The orbital-integral calculation and the transfer by matching traces come
from Clozel and Labesse, *Orbital integrals and distributions*, Clay Math.
Proc. 13 (2011), Theorem 2.2, printed p. 109, and Lemma 3.2 and Proposition
3.3, printed pp. 111–112, for the untwisted case.
