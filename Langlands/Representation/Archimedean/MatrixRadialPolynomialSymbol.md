# Polynomial symbol of the normalized radial recursion

`MatrixRadialPolynomialSymbolStatement` gives a denominator-cleared identity
for the Vandermonde-normalized matrix radial recursion over a
characteristic-zero field \(k\). The root product \(\Delta\) is the
product of \(X_i-X_j\) over ordered distinct pairs. For each degree \(r\),
the sum of the numerators `matrixRadialNumerator` is
\(\Delta^r q_r(Y)\), where `matrixRadialPolynomialSymbol` is the spectral
polynomial \(q_r\) over \(k\).

The polynomial recursion comes from applying the product rule to the normalized
recursion with denominator \(\Delta^r\). The cofactor of \(X_i-X_j\) clears the
root ratio \(X_i/(X_i-X_j)\). After embedding in the Cartan function field over
the spectral field, `matrixRadialRationalSymbol` identifies the sum divided
by \(\Delta^r\) with a spectral rational function. Evaluation at
\(X_i=i\), with indices starting at zero, gives the same function as a polynomial
in \(Y\) because the evaluated denominator is a nonzero scalar in \(k\).
Injectivity then gives the identity in the polynomial ring.

`matrixRadialPolynomialSymbol_topDegree` shows that
\(q_{r+1}-\sum_i Y_i^{r+1}\) has total degree at most \(r\). The proof
interchanges the two polynomial rings to measure degree in \(Y\).
The only term in the numerator recursion that can raise that degree is
multiplication by \(\Delta Y_i\), giving leading contribution
\(\Delta^{r+1}Y_i^{r+1}\) in each entry. Clearing the root product does not
affect spectral degree, as multiplying a coefficient by the nonzero root
product preserves whether it vanishes.
