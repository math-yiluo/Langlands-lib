# The total trace volume of the compact unitary group

For Haar measure of exponential density one for the absolute trace Gram
density, the compact group \(U(k)\) has total mass
\[
\operatorname{vol}_{\mathrm{tr}}(U(k)) =
\prod_{j=0}^{k-1} \frac{(2\pi)^{j+1}}{j!}.
\]

In rank zero the exponential box for the empty basis is the entire group for
every positive side length. Its denominator and Gram determinant are both
one, so its mass is one by the exponential density limit. Induction using
`measureReal_definiteSignature_succ` then gives the product. The pushforward
along the continuous equivalence to the matrix unitary group preserves the
total mass.
