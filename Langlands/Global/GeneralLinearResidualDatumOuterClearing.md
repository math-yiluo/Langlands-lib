# From two-block restrictions to an adjacent permutation

`HasOuterClearing` asks for `HasBlockSwapPointClearing` of every
`adjacentOuterSection` obtained by fixing the complementary Levi coordinates
and the right compact argument. The active coordinates of the translating
element are required to be the identity. `HasOuterClearing.adjacent` proves
`HasAdjacentValue` at every adelic point for a cuspidal datum section with
trivial split-centre characters under this hypothesis. The possible pole at
one is allowed only when the two positive-rank cuspidal classes agree.

The proof uses `HasAdjacentValue.of_blockSwap` to reduce to compact output
points and arbitrary source Levi translates. `exists_adjacentLeviPair`
splits the translating element into a complementary element and the image
of a two-block Levi element $z$. The former enters `adjacentOuterSection`,
which is a section by `adjacentOuterSection_isSection`. For the latter,
`HasBlockSwapPointClearing.levi` applies to this section.

`adjacentOuterSection_leviIntegral` compares the result to the ordinary
integral required for the compact reduction. It uses the matrix integral
formula from `GeneralLinearAdjacentSwapSectionEulerProduct`. On the open
cell the determinant norm of the Weyl element times the unipotent is one.
Consequently the determinant twist contributes just its value at the
embedded $z$, a nonzero constant. The matrix restriction agrees with the
group-scheme restriction by `adjacentSwapRestriction_eq_matrix` and the
Levi embedding identity. Removing the constant preserves pair clearing.
Finally `isBlockSwapSelfPair_dual_iff` identifies its criterion with equality
of rank and cuspidal class by the double-dual identity.
