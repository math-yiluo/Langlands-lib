# Continuing products on a common dense open set

`sameLeviProductContinuation` proves
[`SameLeviProductContinuationStatement`](SameLeviProductContinuation.md).
This is an analytic step in the p-adic application of AGIKMS,
arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and Appendix A.6, pp. 151–156.
It concerns unnormalized operators among parabolics with a common Levi.
The archimedean argument is separate.

## Scalar numerators

Write \(a,b,c\) for the analytic denominators furnished by `MeromorphicOn`
for \(J_z(P,R),J_z(P,Q),J_z(Q,R)\), respectively. The set
\[
  D=\{z\mid a(z)\ne 0,\ b(z)c(z)\ne 0\}
\]
is open and dense. Indeed \(b\) and \(c\) are simultaneously nonzero
somewhere by density, so the same argument applies to \(a\) and \(bc\).
These denominators depend only on the operators.

Fix a flat family \(f\), a point \(k\in K\) and an algebraic linear
functional \(\ell\) on the inducing space. Write \(T(u)=\ell(u(k))\).
The lemma `entry_numerator` applies \(T\) to a finite expansion in flat
sections after clearing the denominator. Each flat section has the same
value at \(k\) as at parameter zero. The resulting sum is therefore
analytic on the entire parameter space. For the direct operator it gives
a numerator \(A\) equal to \(a(z)T(J_z(P,R)f_z)\) on \(D\).

Expand the first operator in the composition as
\[
  b(z)J_z(P,Q)f_z=\sum_i d_i(z)v_{i,z}.
\]
For each flat \(v_i\), form the scalar numerator \(C_i\) for the outer
operator \(J_z(Q,R)\). By linearity, \(B=\sum_i d_i C_i\) is analytic
and equals \(b(z)c(z)T(J_z(Q,R)J_z(P,Q)f_z)\) on \(D\).

The nonempty open set supplied for this particular test meets \(D\).
On their intersection \(bcA=aB\). The analytic identity theorem on the
complex normed parameter space extends this equality everywhere. Cancelling
on \(D\) gives the desired scalar equality there. At any parameter in
\(D\), extend an arbitrary input to a flat family. The algebraic dual
separates values on \(K\), and \(G=R.P\,K\) makes those values determine
the output section. Thus the same \(D\) works for all inputs and tests.

## Consequences for families of integrals

The following three results are in `SameLeviFamily.MeromorphicOn`.

* `product_of_open` specializes the comparison to an identity on all
  sections on one nonempty open set for the chosen triple.
* `diagonal_of_realizes` uses a mass-one measure on the diagonal quotient.
  Every class equals the class of the identity, so the integral at \(x\)
  has constant integrand \(f(x)\). For a closed Levi and a smooth inducing
  representation, uniqueness of the weak integral identifies the operator
  with the identity on its open region of realization. Apply the scalar
  numerator argument to compare this entry with the constant value of the
  flat input on \(K\). Cancellation gives the identity on a dense open set.
* `products_of_open` takes a finite set \(S\) of parabolics and a
  natural-valued function \(d\) on pairs. Apply the first result to the
  finitely many triples with \(d(P,R)=d(P,Q)+d(Q,R)\) and the second to
  every diagonal. Finite intersection preserves openness and density.
  On that intersection `AdditiveOn S d` and all diagonal identities hold.

The original open regions need not overlap. The argument assumes
meromorphy, flat extensions, the indicated parabolic factorizations and,
for the last result, integral realizations and mass-one diagonal measures.
It still requires an open comparison for each additive triple.
