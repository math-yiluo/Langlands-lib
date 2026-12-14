# Rational powers and the determinant correction in the adelic cover

`kpTraceDeterminantCorrection` expresses the determinant part of the twisted star map using the common coefficient group of the number field. For a rational matrix $x$ it evaluates the place pairing on two copies of the local determinant and raises it to $-c\binom n2$.

The local determinants come from the rational determinant. The pairing is trivial on units almost everywhere, and the rational determinant is a unit almost everywhere. Thus the corrections have finite multiplicative support. `kpTraceDeterminantCorrection_product` uses Hilbert reciprocity for the Steinberg symbol and the integer power homomorphism to prove that their product is one.

`kpTraceLocalPower` takes the raw degree-$n$ power lift at each place. For any restricted family above the rational lift of $x$, `kpTraceLocalPower_eq` identifies this with the $n$-th power of the corresponding entry, since the central kernel has exponent dividing $n$. Multiplication by a finitely supported family of coefficients with product one does not change the image under the cover map. Hence `kpTraceLocalPower_corrected` realizes the rational lift of $x^n$ using the corrected powers.

`kpTraceLocalPower_product` combines this observation with the determinant product formula. It permits an additional sign family under the explicit assumptions of finite multiplicative support and product one. Reciprocity of the additional signs in even degree is a separate question.
