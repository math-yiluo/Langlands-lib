# Detecting the ordinary contribution with regular tests

`kpRankTwoRegularMatchingReduction` proves `KPRankTwoRegularMatchingReductionStatement`, assuming the regular matching assertion and the local residual hypothesis.

Apply `kpCoverPacketLinear` to choose a Lie atlas and an initial set of places. Enlarge the requested set to include this one and the bound for regular matching in that atlas. Extend the given orthogonal family in the selected packet to a discrete decomposition. Apply regular matching to that decomposition and use its labels in the linear covering expansion. This gives the trace class needed for matching, and hence an ordinary decomposition with its family of operators.

The coefficient of a packet member is the product of its distribution characters at the selected places. Obtain a tuple with nonnegative integral coefficients and a nonzero coefficient at the given summand by `exists_integral_product_test`. The isotypic hypotheses imply genuineness, so anti-genuine projection at each place preserves the coefficients.

Apply `kpArchRegularPacket` using a place outside the enlarged set. For the required density, take the Harish-Chandra atlas in the matching hypothesis and restrict the central equations to the given central sector. In `kpCoverPacketDensity_of_central` put the finite tests on the left and the outside projection on the right. The linear expansion gives the individual irreducible traces, trace class, the diagonal weight formula and summability. This gives a density in the original atlas. For regular pairs, combine the word sum and fibre information of that expansion with the ordinary operator properties and line trace supplied by matching.

The detected ordinary summand is outside spherical by its outside eigenvectors. Its positive weight at a regular pair gives the factorization required by the last clause of `kpArchRegularPacket`. This yields the square comparison with a singleton ordinary index and the specified common linear spectrum.
