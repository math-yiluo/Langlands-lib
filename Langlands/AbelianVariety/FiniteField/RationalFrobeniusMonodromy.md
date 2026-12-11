# Finite-field Frobenius as rational prime Tate monodromy

Let \(A\) be an abelian scheme over a finite field \(k\) and let
\(\ell\) be invertible in \(k\). The arithmetic Frobenius of
\(\overline{k}\) acts on its rational prime Tate module through
`rationalTateFrobeniusMonodromy`. The theorem
`rationalTateFrobenius_eq_monodromy` identifies its linear map with
that induced by the scheme Frobenius of \(A\). On the integral Tate
module, the comparison with compatible geometric points identifies
geometric monodromy with the Galois action and scheme homomorphisms
with their maps on points. Extending scalars gives the rational
identity.

`rationalMonodromy_inv_pointGeometricFrobenius` computes the
operator for the inverse of the precomposition loop of the \(m\)-th
power of geometric Frobenius. The action on every finite étale fibre
identifies that loop with the \(m\)-th power of inverse arithmetic
Frobenius. Taking its inverse and applying the monodromy
representation gives the \(m\)-th power of scheme Frobenius.
