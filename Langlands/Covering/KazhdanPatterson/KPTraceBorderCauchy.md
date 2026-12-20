# Bordered Cauchy determinants under squaring

Let \(x\) and \(u\) be lists of \(k\) and \(k+1\) positive numbers with
disjoint sets of values and with \(x\) injective. The matrix
`borderCauchy x u b` has first row \(b\) and remaining rows
\((1/(u_j-x_i))_j\). Write \(D(x,u;b)\) for its determinant and
\(p(x)=\prod_{i<j}(x_i+x_j)\). The products defining `realColumnWeight`
in `KPTraceRealColumn` motivate the following two identities.

* `borderCauchy_det_sq` gives
  \[
    p(x)p(u)D(x,u;1)=
    \left(\prod_{i,j}(x_i+u_j)\right)D(x^2,u^2;1).
  \]
* `borderCauchy_det_add_div` gives \(D(x,u;1+t/u)=2D(x,u;1)\)
  if \(\prod_j u_j=t\prod_i x_i\).

For the proof, let \(d=0\) or \(1\), take \(b_j=u_j^{-d}\), and multiply
column \(j\) by \(u_j^d\prod_i(u_j-x_i)\). The resulting rows evaluate
polynomials of degree at most \(k\) at \(u\). They are the nodal polynomial
for \(x\) and the polynomials \(z^d\prod_{l\ne i}(z-x_l)\).
The determinant is therefore the Vandermonde determinant of \(u\) times
a constant independent of \(u\). Evaluating at the list formed by
prepending zero to \(x\) gives a triangular matrix. This yields the
constant \((-1)^{k+\binom{k}{2}}(\prod_i x_i)^d\det V(x)\), where
\(V\) denotes the Vandermonde matrix. Comparing the two evaluations
for \(d=0\) at the original and squared nodes gives the first identity.
Combining the formulas for \(d=0,1\) by linearity in the first row
gives the second.
