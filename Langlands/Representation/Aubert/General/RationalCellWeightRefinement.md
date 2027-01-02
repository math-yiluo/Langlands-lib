# Refinement of balanced cell weights

Fix a standard Levi $M_K$. An intrinsic parabolic with label $J$ in its
rational points gives the ambient label $I$ by `innerFaceIndex` in
`RationalFaceSurjection`. Let $D_I(L)$ denote the product of the two
radical volumes `cellVolumeProduct` in `RationalCellWeights`.

`IsCellWeightRefinement` imposes the formula

$$h(I)D_I(L) = h(K)D_K(L)\, a(J)D_J(H).$$

Here $L$ is a compact open subgroup with the two Iwahori decompositions at
$I$ and $K$, and $H$ is the preimage of $L$ under the literal embedding of
$M_K$ into the ambient group. The equation requires the Iwahori
decomposition of $H$ at $J$. The volumes on the right at $J$ are intrinsic
to the Levi.

`RationalCellWeightRefinementStatement` asserts that for any balanced
$h$ and any $K$ there is one balanced $a$ satisfying this formula for all
$J$ and all such pairs of levels. This internal normalization condition
comes from multiplying the two ratios of volumes in the staged cell unit
formula `General.CellChart.stage_unit` for opposite choices of the
inducing parabolic. The comparison of the maps themselves is separate.
