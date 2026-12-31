# The six initial tests in one Levi

This reduction for AGIKMS, Theorem 6.5.1, p. 114, uses the actual rational flag rectangle and the compact masses and scalar ratios attached to its six arrows.

`InitialTests` compares a single raw family on the original Levi with the integral on each successive pair of pulled back flags. Each test uses the compact mass of the corresponding arrow, near its own initial parameter. The scale ratio is required to equal the reciprocal normalizing factor on vertical arrows. It includes the same additional left factor on the two horizontal arrows.

`InitialTests.entries` constructs the six comparisons of normalized operators and measures. The first arrow of either path uses the original pair of flags. For the four remaining arrows the preceding representatives are products of identities and the fixed horizontal lift. Membership of that lift in the compact open subgroup suffices for transport of the orbit masses. The four identifications of inducing actions in `FlagFromSource` then give the required translated operators. This construction assumes the original raw integral formulas and the scalar identities. It needs no common initial point for the six comparisons.
