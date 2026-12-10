# Last-row product boxes in basis coordinates

The last-row chart uses a basis \(b\) for the upper-left skew-Hermitian
block and the real coordinate basis for the horizontal directions. The
horizontal basis contains the real and imaginary entries of the last row
and its final imaginary diagonal entry.

`image_unitaryLastRowBasisChart` splits the box by the two coordinate
bases and transports its image to the matrix unitary group. The resulting
set is the product of the upper-left exponential box and the horizontal
exponential box.

`tendsto_unitaryLastRowBasisChartMass` composes the derivative of the
product chart with the coordinate basis map. The trace Gram determinant
is invariant under the reindexing used for the combined basis. Its
horizontal square-root factor is \(2^m\) for the passage from \(U(m)\) to
\(U(m+1)\), so a Haar measure of exponential density \(c\) has normalized
product box mass tending to \(c\,2^m\sqrt{|\det \operatorname{Gram}(b)|}\).
