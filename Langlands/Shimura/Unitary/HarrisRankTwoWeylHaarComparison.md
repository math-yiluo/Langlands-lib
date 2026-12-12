# The rank-two Haar comparison for a weighted inverse Weyl discriminant

`HarrisRankTwoWeylHaarComparisonStatement` compares two nonnegative integrals on
the Harris unitary matrix group of signature `(1, 1)` at the distinguished
place; the set of places is finite and the group carries its Borel σ-algebra. Given a measurable nonnegative weight \(W\), the integrand at a matrix
\(x\) is \(W(H(x))/\sqrt{|D(x)|}\), where \(H\) is the squared Hilbert–Schmidt
height and \(D\) is the ordinary Weyl discriminant. The first integral evaluates
this function at the distinguished matrix multiplied on the left by the swap.
For every Haar measure on the unitary group it is bounded by the integral
without the swap. When the distinguished place is the only real place, the
swap carries the positive multiplier component to the negative one.

The comparison follows from Haar integration in ball and compact coordinates
(`exists_harrisBallHaar_lintegral`), the compact orbit decomposition of the
ball section (`exists_harrisBallSection_eq_compact_mul_boost_mul_compact`),
and the rank-two matrix inequality `harrisRankTwoWeylDiscriminant`. The proof
uses the ball and compact coordinates for both integrals with the same Haar
normalization scalar. At each ball point, it writes the section as a boost
between two compact factors. The distinguished compact matrices are diagonal
with unit-modulus entries. The swap exchanges these entries, and diagonal
circles realize the exchanged phases in the compact subgroup.

Rotating a compact factor from the left of the matrix expression to the right
preserves the Weyl discriminant by conjugacy and preserves the height because
its diagonal entries have unit modulus. This moves the two compact factors
into the integration variable. Left and right invariance of compact Haar
measure then reduce the inner integrals to averages over a boost times a
single compact element, with the swap on the left in the first average. These
two matrices have the same height, and the swap increases the absolute
Weyl discriminant. Integrating the resulting inequality over the ball gives
the comparison.
