# Transfer through a degree power

Write the point groups additively. On the point and Lie sides, assume
inclusion followed by transfer is multiplication by \(d\) on the
original quotient. On the Lie side the maps are linear over a ring in
which \(d\) is a unit. `transfer` composes the point inclusion, the
induced comparison, and the Lie transfer map, then multiplies the
result by \(d^{-1}\).

The induced comparison commutes with the composite endomorphism
of the intervening object. `transfer_square` uses this square to
identify the comparison after applying the Lie inclusion. The
inclusion is injective by the degree identity. If multiplication
by \(d\) is injective on the original point group, the comparison
is injective. A Lie class \(Y\) has a preimage obtained by applying
the Lie inclusion to \(d^{-1}Y\), the inverse induced comparison,
and the point transfer. `transfer_map` uses the same degree identity
for a composite to a second induced object.

This is the algebraic restriction and norm computation for the
weakly induced torus comparison in Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Proposition B.6.9 and the proof
of Proposition B.6.6.
