# Determinant and measure weights for the two Jacquet integrals

For a conjugated rectangle, `map_upperCoordinates` applies the rectangular
Haar scaling formula to the two diagonal blocks. `inductionWeight` gives the
complex determinant powers of the corresponding left Levi factor in normalized
induction. `jacquetWeight` is the product of these two factors, with the original
block ranks as arguments. The swapped product has the opposite block order
and parameter `−s`.

To compare them, the proof writes both weights as exponentials using the real
logarithm of the positive normalized absolute value of `a`. The determinant of
`diag(a^m, …, a, 1)` contributes the exponent
`∑_{i=0}^m (m−i) = m(m+1)/2`. With both diagonal blocks inserted, the difference
of the weight exponents is `(m+1)(n+1)s`. The normalization
`|a| = q^(−ord(a))` converts this to the spectral monomial
`(q^(−s))^((m+1)(n+1) ord(a))` in `jacquetWeight_change`.

These weights are derived from the two-block normalized covariance formulas
in [Induction](Induction.md) and the rectangular coordinate change in
[LocalCoefficientCharacterChangeGeometry](LocalCoefficientCharacterChangeGeometry.md).
