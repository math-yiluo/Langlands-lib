# The unit factor in the adjacent comparison

`HasExactAdjacentNormalization` requires the standard Kirillov measure and the last-row formula to be compatible with forward factor one. If the pairing is normalized by scaling a reference measure by the positive forward factor for that measure, the rescaling law gives this property.

`exactAdjacentNormalization_zero` proves it for a rank-one smaller block. The predecessor quotient is a point. Write $d$ for the total measure of the trivial rank-one unipotent. The Whittaker pairing is an integral of a constant and hence equals $d$ times the invariant inner product. The quotient pairing therefore uses $d^{-1}$ times the unit point mass. This is precisely the factor in `hasAdjacentForwardFactor_zero`.

`exactAdjacentNormalization_succ` is conditional on the reflected Kirillov pairing for the inverse character using the principal orbit mass ratio as its scalar. Reflection preserves the unipotent Haar measure and the JPSS quotient measure. Transport of the two pairing identities then gives the standard pairing with that same scalar, and the positive-rank last-row reduction supplies the corresponding forward factor.
