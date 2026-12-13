# The block swap in the standard-family Weyl sum

`blockSwapMatchingWeylIndex` is the Weyl class of the permutation matrix that
exchanges the two consecutive blocks in the source parabolic. Its inverse
translates each target block to its source position, preserving the order
of coordinates inside the block. The adjacent roots of the target Levi
therefore map to adjacent roots of the source Levi. Both Levis have the same
number of simple roots, so the inclusion is an equality.

The compact-height Gram identity indexes the Weyl terms by such classes.
Two normalizer lifts of the same class differ on the right by a rational
point of the torus centralizer, which lies in the source standard Levi.
For a source section invariant under the unipotent radical and rational
Levi points, the ordinary intertwining operator is independent of this
change of representative. Thus the Weyl term on the two-block spectral
line has the operator `blockSwapIntertwiningOperatorOnLine`, with the
parameter transported by `blockSwapLineFamilyParameter`.

The calculation identifies the block-swap term in the Weyl sum used in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.2.

The theorem `blockSwapMatchingWeylIndex_eq_or_one` classifies the matching
classes. The inverse of any matching class acts on the coordinate characters
by a permutation. A match of adjacent roots forces a match of their ordered
coordinate pairs, so this permutation translates each consecutive target
block to an interval of source coordinates. Surjectivity forces one of the
two intervals to start at zero. Injectivity and the block lengths then fix
the other interval. Translation in the original order gives the identity
and forces the cuts to agree. Translation in the exchanged order gives the
block swap. Faithfulness of the character action lifts the permutation
comparison to the Weyl classes. For coincident cuts,
`blockSwapIdentityMatchingWeylIndex` supplies the identity class in the sum.
