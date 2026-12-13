# The norm-one Levi pairing in the two-block Gram formula

`blockSwapLeviPairingOnLine` pairs the ordinary two-block line operator
with a fixed inducing test over the norm-one Levi quotient at a compact
point. On the initial vertical contour the pairing equals the one used
in the compact-height Gram formula for the block-swap Weyl class. The
comparison uses the representative-independent family operator and the
coordinate identity \(z=\sigma+2\pi i x\).

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
§8.2, gives automorphy of the intertwining output for sufficiently
regular parameters. The relative line reaches this region on a right
half-plane. At a compact point, slicing the target inducing test gives
a Levi cusp form. The pairing with the automorphic intertwining output
is therefore absolutely convergent on that half-plane.

`HasBlockSwapIntertwiningLinePoleProfile.of_le` restricts the profile to
a smaller right half-plane. Every linear functional on the span over
that half-plane extends to the original span by a linear left inverse
of the inclusion. The continuation theorem uses this restriction to
choose a common half-plane where the Levi pairing converges absolutely.
The pairing appears in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §II.2.
