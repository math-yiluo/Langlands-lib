# Centered segment coordinates for Speh blocks

A Speh datum has positive rank and length. Writing these as successors
gives the rank and length coordinates of the equal-rank segments in
Mœglin and Waldspurger, §I.8. The size of each coarse block is the
product of the two successors. Summing these sizes identifies the
original block shape with `segmentBlockShape`. The given isomorphisms
then transport the Speh relations onto the original coarse blocks.
The parameters and permutations retain their original indices.

The local image hypothesis for the segment diagram follows by applying
the Langlands quotient image result to each centered segment. The
decreasing exponent function becomes `k_i / 2 - j` at position `j`
of the segment of length `k_i + 1`.
