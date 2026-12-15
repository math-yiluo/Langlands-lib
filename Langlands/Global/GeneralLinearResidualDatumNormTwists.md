# Blockwise norm twists from higher packet detection

`HasDatumHeightExponent D f s` means that the complex linear span of translates of
$f$ contains a continuous nonzero function $g$ on the space of block heights
such that $g(x+tY_i)=\exp(-s_i t)g(x)$. Here $Y_i$ is the image of the $i$th
coordinate vector under `cuspidalDatumCentreProjection D`.

`exists_datum_normPower_spectrum` applies this condition to a translated profile
pairing arising from higher packet detection for an irreducible discrete summand.
For any supplied finite induced constituent presentation as in the theorem, the
multiset of its Satake parameters at almost every finite place is the sum of those
of the detecting blocks, each scaled by the uniformizer value of $|\cdot|^{s_i}$.
The same tuple $s$ works at all these places.

This is a consequence of `exists_continuous_heightHeckeSolution` and
`exists_height_normPower_twist`. The former supplies a continuous pairing nonzero
at zero. Apply the latter with one index for each entry of each block. All entries
in a block have the same projected direction, so the first entry gives the common
exponent. Expanding the multiset map as a sum of singletons and summing over the
dependent index type by blocks proves the equality with multiplicities. This
argument does not determine the spacings of the exponents.
