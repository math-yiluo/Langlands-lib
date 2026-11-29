# Scalar extension of the regular set

Let \(E/F\) be a field extension and let \(A\) be a
finite-dimensional associative \(F\)-algebra. The theorem
`regularScalarExtension` proves `RegularScalarExtensionStatement`.
The rank of the commutator Lie algebra of \(A\) equals that over
\(E\) of \(E\otimes_F A\). An element \(X\in A\) is regular if
and only if \(1\otimes X\) is regular in the extended algebra.
The field, extension and algebra universes are independent.

For pure tensors \(a\otimes X\) and \(b\otimes Y\), the
commutator in the extended algebra is
\[
[a\otimes X,b\otimes Y]=ab\otimes[X,Y].
\]
This identifies the scalar extension of the whole linear family
of adjoint endomorphisms with that of the extended algebra.
In a scalar-extended basis the generic characteristic polynomial
is obtained by mapping its coefficients along the field inclusion.
This map is injective on multivariate polynomial coefficients, so
the least index of a nonzero generic coefficient is preserved.
For the particular endomorphism at \(X\), the coefficient at
that index maps along \(F\to E\). Its nonvanishing is equivalent
over the two fields.

The rank and regularity conventions are those in Harish-Chandra's
*Admissible invariant distributions on reductive \(p\)-adic groups*,
Introduction, printed p. 2, implemented in `RegularSet`. The
generic family argument applies to every field extension.
