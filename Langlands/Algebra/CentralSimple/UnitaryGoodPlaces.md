# The ambient determinant condition outside finitely many places

`eventually_chartNormCondition` is a cofinite statement on the finite
places \(w\) of the number field \(F\). For the separable quadratic
extension \(E/F\) and the central simple \(E\)-algebra \(B\) with its
unitary involution \(\tau\), it gives `ChartNormCondition` at each
nonsplit \(w\) in every positive even matrix size. The finite
exceptional set depends only on the ambient data.

Fix an \(E\)-basis \(b_i\) of \(B\). The multiplication coefficients,
the coordinates of the \(\tau(b_i)\), and the coordinates of the
regular-trace dual basis are finite families of elements of \(E\).
Each is integral at almost every finite place of \(E\).
The bad places of \(F\) lie below the finitely many places of \(E\)
where these conditions fail or where the extension ramifies.

At a remaining nonsplit place, write \(L=E_q\) and let \(O\) be its
valuation ring. In a given matrix identification of \(L\otimes_E B\),
`exists_integral_basisChange` gives coordinates in which all
\(1\otimes b_i\) are integral matrices. For an integral matrix \(X\),
the coefficients of its preimage in the extended basis are the
regular traces of its products with the images of the dual basis
elements. These products are integral matrices, and their regular
traces are integral because the standard matrix units form a basis
in which left multiplication has integral entries. Since conjugation
preserves the valuation and the \(\tau(b_i)\) have integral
coordinates, the adjoint in the changed coordinates preserves the
integral matrix order.

For the basis change \(P\) and the original Gram matrix \(H\), write
\(H'=P^*HP\). Apply the order condition to matrix units to see that
\((H')^{-1}E_{ij}H'\) is integral. `exists_det_valuation_eq_pow` gives
\(v(\det H')=v(a)^d\) for a nonzero entry \(a\) of \(H'\). The signed
determinant of \(H'\) has the same valuation and is fixed by conjugation.
In even degree `exists_conj_mul_eq_of_valuation_pow` gives a norm
preimage. Dividing it by \(\det P\) gives a preimage of the signed
determinant of \(H\).

This derives the ambient order condition from the argument in Kneser,
*Lectures on Galois Cohomology of Classical Groups* (1969), §5.7,
printed p. 86 (PDF p. 92), using the regular-trace dual to check the
integrality of coordinates.
