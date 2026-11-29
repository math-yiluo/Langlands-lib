# Orbital local constancy in a subalgebra spanned by central powers

Let \(F\) be a locally compact nontrivially normed field and \(A\) a
finite-dimensional associative \(F\)-algebra with the module topology.
Suppose an \(F\)-subalgebra \(C\) containing \(X\) has a finite basis
\(z_i X^{d_i}\) with \(z_i\in C\cap Z(A)\). The field, the algebra and
the basis index type may lie in independent universes.
`OrbitalPolynomialConstancyStatement` gives two conclusions.

- On a neighborhood of \(X\) in \(C\), the unit stabilizer of \(Y\)
  equals that of \(X\).
- For each Schwartz–Bruhat function \(f\) on \(A\), there is a
  neighborhood of \(X\) in \(C\) on which
  \(f(gYg^{-1})=f(gXg^{-1})\) for every \(g\in A^\times\).

The evaluation \(P_c(T)=\sum_i c_i z_i T^{d_i}\) commutes with
conjugation because the \(z_i\) are central. The basis expresses
\(Y\) as \(P_{c(Y)}(X)\). The matrix with columns \(z_iY^{d_i}\) in
the original basis is continuous in \(Y\) and equals the identity
at \(X\). Inverting it near \(X\) gives continuous coefficients
for \(X=P_{r(Y)}(Y)\). These two expressions give the equality of
stabilizers.

Near \(X\), the inverse coefficients \(r(Y)\) lie in one compact
set. If either of the two tested conjugates lies in the support of
\(f\), the expression for \(X\) confines \(gXg^{-1}\) to the union
of that support's closure and its compact image under the inverse
evaluations. On this compact set the tube lemma gives a single
neighborhood on which local constancy of \(f\) makes the two
evaluations agree. Outside the compact set both evaluations vanish.

This is an algebraic and topological route to the pointwise local
constancy used in Harish-Chandra's *Admissible invariant distributions
on reductive \(p\)-adic groups*, §1.1, Corollary 1.3, printed p. 6.
The basis hypothesis identifies the slice to which the argument
applies. The conclusion is an equality of test pullbacks, so it also
gives equality of convergent orbital evaluations against a common
quotient measure.
