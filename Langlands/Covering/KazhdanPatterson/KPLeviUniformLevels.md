# A common finite exceptional set for the block levels

`HasUncorrectedLevel` asks that the lifted level at a finite place be open
and that its image under the adelic determinant lie in `principalPowerLevel`.
The latter subgroup is open. Its inverse image is a neighbourhood of the
identity, so it contains the images of the local levels at almost all
places. The openness of those levels holds cofinitely by the cover data.
`eventually_uniformLevels` intersects these conditions for the covers
`C.inRank (m+1)` over the finite range `m ≤ r`.

At a tame place satisfying this condition for a given block, the rational
block inclusion agrees on the lifted level with `fullAdelicBlock` by
`rationalAdelicBlock_eq`. The local inclusion `tamePlaceBlock` carries the
level into the split ambient level and has its projection in the Levi.
`fullBlockInclusion_level` expresses this in the twisted coordinates, and
`fullBlockInclusion_fixed` shows that a nonzero vector fixed by the Levi
level also gives nonzero fixed space in that block. The construction uses
only the given covers, independently of the representation on the Levi.
