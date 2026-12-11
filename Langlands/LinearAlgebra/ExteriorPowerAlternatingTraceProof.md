# Alternating exterior-power traces compute a determinant

The proof uses the wedge basis indexed by subsets of a finite basis of `E`.
For each subset, the corresponding diagonal entry of `Λ^q A` is the
determinant of the restricted coordinate matrix. This follows from the
formula for the dual wedge basis. Summing the diagonal entries gives the
sum of principal minors of order `q`. Mathlib's
`Matrix.charpoly_coeff_eq_sum_minors` identifies each sum with the signed
characteristic polynomial coefficient. The proof evaluates the polynomial
at `1` and reverses the order of its coefficient sum.

This determinant expression of the virtual exterior-power character is
used in the compact calculation in Labesse, *Pseudo-coefficients très
cuspidaux et K-théorie*, §7, proof of Proposition 12, p. 615.
