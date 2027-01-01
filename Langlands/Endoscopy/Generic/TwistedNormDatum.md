# Normalized orbital data on separable norm fibers

Let θ be a continuous involutive automorphism of GLₙ(E), with E a complete
nontrivially normed nonarchimedean local field of characteristic zero.
Fix a Haar measure on this group. For each nonempty matching set, assume
there is a member z whose twisted norm z θ(z) has separable characteristic
polynomial, such that membership is exactly equality of this polynomial.
This form of the hypothesis allows a single reference match, as in
`SignedNormChart`.

`TwistedNormDatumStatement` asserts existence of a `TwistedTransferDatum`
with that class system, the given factor function and normalized measures
at each representative. Normalization requires a two-sided Haar measure
on the twisted centralizer and a compatible measure on its left coset
space. The transfer datum includes measures at other elements, where
normalization imposes no condition.

For *every* normalized choice representing the given sets, the weighted
twisted orbital sums are distributions. Pulling the sums back by
`tensorLift` on regularly dilated tests gives `EventuallyLinear` along
each contracting sequence. For each fixed two-term linear combination,
one threshold works for all matching sets. This also applies to a new
normalized choice obtained by changing the measures and factors.

This internal consequence of finite rational classes, quotient integration
and closedness supplies the source linearity used by `PrincipalCosets`.
It prescribes neither a particular absolute factor nor the coset matching
equations.
