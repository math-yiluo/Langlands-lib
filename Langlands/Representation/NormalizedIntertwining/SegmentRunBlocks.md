# The Speh blocks of an arrangement

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunBlocks`.

For an arrangement of segment members into items (module `SegmentRunArrangement`) and rational
families `Qi x` of the reversal `N(Fin.revPerm, itemBlocks x, ·)` of every item, the block of an
item is the image of its reversal at the real offsets of the item: `localImage` (module
`RefinedLocalImage`) for the arrangement's refinement. When `Qi x` is a normalized presentation
regular at the source offsets, this image is MW's Speh block `J(δ, a, b)` of the item. The
statements about these blocks are instances of the general statements of `RefinedLocalImage`.

## Declarations

- `arrTargetRefinement`, `arrTargetBlocks`: the refinement and blocks of the reversed items.
  They are definitionally the refinement and blocks of the items.
- `arrJ`: the block of every item, the image of its reversal at the real offsets.
