# A local lift of the spherical transfer unit

Arthur's proof of Corollary 5.2 in *A stable trace formula III. Proof of
the main theorems*, §5, pp. 71–73, inserts a unit at an auxiliary finite
place with a restriction on the spectrum. Here is a sufficient condition
for that lift in the source product construction.

`SourceFactor.supported_of_level` considers a compact central test
bi-invariant under a compact open subgroup $K$. The ordinary valuation
height is zero on $K$ by `zero_on_compact_height_kernel`, applied to the
zero chart on the subgroup. Consequently the height selection in
`sourceRepresentativeTest_apply` preserves bi-invariance. Each row in
`sourceLevelKernel` vanishes on this representative by
`sourceLevelKernel_zero`. If all rows with labels outside the allowed set
lie in this kernel, the original test belongs to the supported space.

For an `Identification`, `level` transports the open transfer level onto
the source group and `compact_level` proves its compactness. The value
of a transfer unit at a point is determined by which central translates
of the point lie in the level. This set is unchanged by left and right
translations from the level. Thus `unit_invariant` gives bi-invariance of
the inverse image of a component unit. In particular `unit_mem` places the
actual unit in the range of the restricted map for a single component,
without a choice of Haar normalization for an indicator.

`TensorMaps.ofComponents` applies the maps componentwise and
`ofComponents_covers` verifies the two local conditions of `Covers`.
At finite places of the prescribed set one assumes a single component
and unrestricted spectral labels. At added places one assumes good
local data and the level kernel condition on the excluded labels.
Goodness already includes the single component condition there.
