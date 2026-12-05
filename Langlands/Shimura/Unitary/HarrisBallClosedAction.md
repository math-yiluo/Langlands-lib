# Uniform polynomial approximation on the closed ball

`ballPolynomialAlgebra` is the uniform closure of the scalar polynomials on
the compact closed ball. It is a closed subalgebra of the continuous functions
on this ball. Substitution by a continuous self-map with coordinates in the
subalgebra preserves it. This follows by polynomial evaluation on generators
and by continuity of precomposition for the uniform norm.

Write the last row of a form-preserving matrix as \((c,d)\). The last-row
identity for the signature form gives \(\sum_i |c_i|^2=|d|^2-1\).
Cauchy–Schwarz bounds the uniform norm of \(z\mapsto cz\) on the closed ball
by \(\sqrt{|d|^2-1}<|d|\). Hence \(cz+d\) is nonzero throughout the closed
ball, and its reciprocal belongs to `ballPolynomialAlgebra` by the uniform
geometric series in \(-cz/d\). The identity for \(1-|a\cdot z|^2\) now shows
that the fractional map takes the closed ball to itself. This defines
`ballClosedCoordinates`. Each coordinate is the product of an affine numerator
and the reciprocal denominator, so it belongs to `ballPolynomialAlgebra`.

The entries of `ballClosedLeviFactorEntry` also belong to this subalgebra
because the Levi automorphy factor is block diagonal with blocks \(A-(a\cdot z)c\)
and \(cz+d\), where \(A\) is the upper left block of the acting matrix.
The multiplication identity for the Levi factor expresses its inverse as the
factor of \(a^{-1}\) at \(a\cdot z\). Thus the inverse entries are obtained by
substitution of the same kind.
