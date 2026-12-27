# Testing the Lie discriminant by reduction

`lieDiscriminantFactor` in [HyperspecialUnit](HyperspecialUnit.md)
is the nonnegative square root of the residue-normalized absolute value
of the Lie discriminant. This page derives a test for the value one
from the determinant in that definition. It is the linear algebra
needed for the normalization in [OrdinaryUnit](../LieTrace/OrdinaryUnit.md).

Let \(F\) be a nonarchimedean local field with ring of integers
\(\mathcal O\) and residue field \(k\). Take finite-dimensional Lie
algebras \(L/F\) and \(L_0/k\) and elements \(x\in L,\ y\in L_0\).
`AdjointCharpolyReduction F x y` means that a single polynomial
\(p\in\mathcal O[T]\) maps to the characteristic polynomials of
\(\operatorname{ad}x\) and \(\operatorname{ad}y\) over the two fields.
Put \(W=\ker(\operatorname{ad}x)\) and \(r=\dim_F W\).
Under this hypothesis `AdjointCharpolyReduction.factor_eq_one_iff` gives

\[
  |D(x)|_F^{1/2}=1
  \quad\Longleftrightarrow\quad
  [T^r]\det(T-\operatorname{ad}y)\ne 0.
\]

The index uses the generic kernel even when the special kernel grows.
No semisimplicity assumption is needed. Interpreting the coefficient
at a specified group rank as regular semisimplicity is a separate step.

## Proof

`lieDiscriminant_eq_signed_coeff` works over any field. The adjoint
endomorphism \(A\) kills \(W\), so its characteristic polynomial is
\(T^r\) times that of its induced map on \(L/W\). This uses
`FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`.
Taking the coefficient at \(r\) gives the constant term on the quotient.
Multiplication by \((-1)^{\dim_F(L/W)}\) recovers the quotient determinant.

`normalizedAbs_integer_eq_one_iff` identifies the unit absolute value
condition with nonzero residue. The order of an integral scalar is
nonnegative and its residue vanishes exactly at positive order.
For a nonzero scalar, the map from an integer exponent to the corresponding
power of the residue cardinality is injective since this cardinality
exceeds one. Hence unit absolute value forces order zero. Conversely,
order zero gives absolute value one.

`lieDiscriminantFactor_eq_one_iff_residue_coeff` applies this calculation
to the coefficient of any integral lift, since the sign has absolute
value one and taking a nonnegative square root preserves the test.
The special polynomial in `AdjointCharpolyReduction` supplies the
right side of the displayed equivalence.

## Integral endomorphisms

For an endomorphism of a finite free \(\mathcal O\)-module, the
characteristic polynomial commutes with scalar extension and is invariant
under conjugation by a linear equivalence.
`lieDiscriminantFactor_eq_one_iff_baseChange_coeff` therefore gives
the test on its reduction as soon as its generic fibre represents
\(\operatorname{ad}x\). If the special fibre also represents
\(\operatorname{ad}y\), `AdjointCharpolyReduction.of_conj` provides
the common lift with both identifications.
