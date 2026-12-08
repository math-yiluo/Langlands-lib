# The reversal inside segments is block diagonal

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReversalBlocks`,
namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`. `F = ℝ` or `ℂ`.

Let `B₀ = segmentShape n k`, `C₀ = segmentBlockShape n k`, `S₀ = segmentRefinement n k` (block
`i` of `C₀` cut into `k_i + 1` blocks of size `n_i + 1`) and `w = segmentReversal k`, the
permutation reversing the order of the blocks inside each segment.

## Results

- `weylRepresentative_segmentReversal'`: the Weyl representative `weylRepresentative F B₀ w` of
  the archimedean intertwining integral (module `Archimedean/Basic.lean`) is the block diagonal
  matrix `C₀.leviEmbedding F (fun i => weylRepresentative F (S₀ i) Fin.revPerm)`. Its blocks are
  the Weyl representatives of the reversals of the segments.
- `inversionRadical_segmentReversal'`: the inversion radical `inversionRadical F B₀ w x` is the
  block diagonal matrix of the inversion radicals `inversionRadical F (S₀ i) Fin.revPerm` of the
  segments. The coordinates `x` are distributed to the segments by
  `segmentInversionCoordinatesEquiv n k`.

## Proof

These are the archimedean forms of `weylRepresentative_segmentReversal` and
`inversionRadical_segmentReversal` of the module
`Langlands.Representation.NormalizedIntertwining.SegmentReversalMatrices`, stated there for
`p`-adic fields. The proofs follow the same steps. The auxiliary lemmas of that module are
private, so they are restated here with a prime: `index_eq_of_shape_eq'`,
`permutedShape_segmentRefinement'`, `segmentStagePermutedIndex'`,
`segmentBlockPermutation_symm_index'`, `segmentBlockPermutation_index'`,
`segmentBlockPermutation_eq'`, `titsExponent_blockPermOf'`, `titsLift_entry'`,
`titsLift_blockPermOf'`, `inversionRadical_entry'`, `segmentInversionRoot_coordinates'` and
`segmentInversionRoot_iff'`.

- The coordinate permutation of `w` is `blockPermOf C₀` of the reversals of the segments
  (`segmentBlockPermutation_eq'`). For a block permutation, the Tits exponents are those of the
  blocks (`titsExponent_blockPermOf'`), so the Tits lift is block diagonal
  (`titsLift_blockPermOf'`). The archimedean Weyl representative is `titsLift F τ` of the
  coordinate permutation `τ` of `w`.
- An entry of the inversion radical is `1` on the diagonal, `x` at an inverted pair of positions
  and `0` elsewhere (`inversionRadical_entry'`). The inversion roots of `w` are the pairs of
  positions inside one segment that `w` inverts (`segmentInversionRoot_iff'`), so the entries
  outside the diagonal blocks vanish. The entries inside block `i` are those of the inversion
  radical of the reversal of segment `i`.

## Source

Mœglin–Waldspurger (1989), §I.8, p. 633: the reversal inside segments is a product of the
reversals of the segments, and the intertwining integral factors accordingly.
