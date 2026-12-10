# Trace-normalized Haar measure in product boost coordinates

`definiteSignatureTraceHaar` chooses the Haar measure of exponential
density one for the real trace pairing on a definite signature group.
`unitaryCompactTraceHaar` transports it to the compact matrix unitary
group, and `unitaryLieCompactTraceHaar` takes the product of the two
compact measures in each signature factor.

The single-factor boost density gives scale \(2^{-a_i b_i}\) for the
product of these compact measures and flat measure on the rectangular
block of size \(a_i \times b_i\). The factorwise pushforward and the
product formula for trace density multiply these scales. Consequently,
`unitaryLieBoostTraceHaar` multiplies the product boost measure by
\(2^{\sum_i a_i b_i}\) and has trace scale one. The exponent counts the
complex rectangular entries, with zero contribution from a block of
size zero.

Uniqueness for positive exponential densities identifies any Haar
measure with prescribed positive trace scale \(c\) with \(c\) times
this normalized boost measure.
