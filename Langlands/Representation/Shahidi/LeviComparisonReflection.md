# Reversal of the signed comparison

`leviLocalCoefficientGammaComparison_of_reflection` deduces the comparison for a generic pair from that for its reflected blocks in reverse order with the character scaled by $-1$. The intertwining and Jacquet measures are rectangular products of the same two scalar measures throughout. The self-dual measure also stays the same under this change of character.

The long Weyl operator identifies each inverse-transpose pullback with `reflectedBlock`. This transports genericity and supercuspidality and inverts the central character. For the gamma certificate, the smooth dual of the reflected first block is equivalent to the original first block by the inverse-transpose theorem and involutivity of reflection. Exchange of the gamma arguments applies to both full Whittaker types, including in equal ranks.

The JPSS character change monomial at $-1$ is constant because its valuation vanishes. For ranks $a,b$ it gives $\omega_1(-1)^b\omega_2(-1)^a$. The first factor cancels the inverse central character contribution in the reversed comparison. Applying `leviShahidiLocalCoefficient_of_reflection` leaves exactly the desired second central character sign.
