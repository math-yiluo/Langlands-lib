# Matrices for block-diagonal permutations

Let `w = blockDiagonalPermutation B S σ` permute the inner blocks of every outer block `g` of
`B` by `σ g` (module `BlockDiagonalStages`). On the coordinates `Fin N`, the induced
permutation of coordinates preserves every outer block of `B` and acts inside it as the
coordinate permutation of `σ g` on `S g`. Consequently the matrices entering the intertwining
integral of `w` (Mœglin–Waldspurger §I.1, printed p. 607) are block diagonal for `B`.

- `weylRepresentative_blockDiagonal`: the Weyl representative of `w` (the signed Tits lift
  `weylRepresentative`) is the block-diagonal embedding
  `B.leviEmbedding F.Carrier (fun g => weylRepresentative (S g) (σ g))` of the Weyl
  representatives of the inner permutations. The coordinate permutation of `w` is the block
  permutation of the inner coordinate permutations (a private lemma), and the Tits lift of a
  block permutation is the block diagonal of the Tits lifts, since its exponents are computed
  inside each outer block.
- `inversionRadical_blockDiagonal`: the inversion radical of `w` at coordinates `x` is the
  block-diagonal embedding of the inversion radicals of the `σ g`, at the coordinates of `x`
  in outer block `g` (`blockDiagonalInversionCoordinatesEquiv`, module
  `BlockDiagonalGeometry`). The proof compares entries: an entry in two different outer blocks
  is zero on both sides; inside an outer block the inversion roots of `w` are those of `σ g`.
- `forwardRadicalPoint_blockDiagonal`: the conjugated radical point is block diagonal in the
  same way.

The statements and proofs follow the uniform case of segment reversals in the module
`SegmentReversalMatrices`, with arbitrary inner shapes and permutations.
