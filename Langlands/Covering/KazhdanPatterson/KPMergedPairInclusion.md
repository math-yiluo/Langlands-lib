# The inclusion of a merged pair of blocks

## Matrix identities

Setting (section `Matrix`): `F` is a field, `B` and `C` are block shapes of `GL_n`, and
`leviBlockInclusion B i M` is the element of the Levi of `B` with `M` in block `i` and the
identity in the other blocks.

- `leviEmbedding_leviBlockInclusion_apply_index`: the entry of
  `B.leviEmbedding (leviBlockInclusion B i M)` at the coordinates `B.index i x`, `B.index i y`
  of block `i` is `M x y`.
- `leviEmbedding_leviBlockInclusion_apply_of_left`, `..._of_right`: if the row (resp. column)
  coordinate is not in block `i`, the entry is that of the identity matrix.
- `leviEmbedding_nested_leviBlockInclusion`: let `P` be a block shape of block `j` of `C`,
  `l` a block of `P` and `a` a block of `B`, with `P.size l = B.size a`. Assume that every
  coordinate `x` of block `l` satisfies `C.index j (P.index l x) = B.index a x` (after the
  cast of sizes). Then including `M₁` into block `l` of `P` and the result into block `j` of
  `C` gives the same matrix as including `M₂` into block `a` of `B`, whenever `M₁` and `M₂`
  have the same entries. Both matrices are the identity outside the common block of
  coordinates, so the proof compares entries using the three statements above.

## Coordinates of the merged pair

Setting (section `Coordinates`): `B` is the uniform shape `(r, …, r)` of `GL_{tr}` with
`0 < r`, `k + 1` is less than its number of blocks, and `C` is a shape equal to the merge
`B.adjacentMerge k hk` of blocks `k` and `k + 1`. `j` is the block of `C` with `j = k` (the
merged block), and `ofPair r r` is the two-block shape `(r, r)` of the merged block, of size
`r + r`.

- `ofPair_size_eq`, `ofPair_size_eq_uniform`: every block of `ofPair r r` has size `r`, the
  size of every block of `B`.
- `adjacentMerge_pair_lt`: `k + l` is a block of `B` for every block `l` of `ofPair r r`.
- `adjacentMerge_index_ofPair`: the coordinate `x` of block `l` of `ofPair r r`, read in the
  merged block of `C`, is coordinate `x` of block `k + l` of `B`. Both sides have value
  `k r + l r + x`, by the Library's formula `CuspidalSupport.LeviAdmissibility.index_val` for
  coordinates as sums of the sizes of earlier blocks.

## Covers

Setting (section `Cover`): the covers `G k = (K k).pointwiseMul (determinantTwist H c)` of
`GL_k(F)` with coefficients the `n`-th roots of unity, `(n : F) ≠ 0`, and `a ^ n = 1` for
every `n`-th root of unity `a`. `mp`, `m₂` and `m` are maps of extensions from the block
Levi cocycles (`blockLeviCocycle`) of `C`, of `ofPair r r`, and of `B` to `G (tr)`,
`G (r + r)` and `G (tr)` respectively, over the identity of the coefficients and the Levi
embeddings. `coveredLeviBlockInclusion` is the inclusion of the cover of one block into a
covered Levi.

- `coveredLeviBlockInclusion_ofPair_zero`, `..._one`: let `x` be in the preimage of the
  matrices in `GL_r(F)` with `n`-th power determinant. Including `x` as block `0` (resp. `1`)
  of `ofPair r r`, and the result into the merged block `j` of `C`, gives the same element
  of the cover of `GL_{tr}` as including `x` as block `k` (resp. `k + 1`) of `B`.

  Proof: both sides are homomorphisms from the cover of `GL_r`. They have the same
  projection, by the nested matrix identity with the coordinates above. They both send the
  coefficients to the coefficients. The Library's
  `coverHom_eq_on_determinantPowerPreimage` (module `KPDeterminantPowerLiftComparison`)
  then gives equality on the determinant-power preimage.

## Origin

The block inclusions are those of Kaplan, Lapid and Zou (doi:10.1090/ert/659), §4.2. The
comparison of nested inclusions on determinant-power preimages uses the comparison-cochain
argument recorded in `KPDeterminantPowerLiftComparison`. These are internal compatibilities,
not statements of the paper. The segment formulas of their Proposition 7.2 rely on them
through the reducibility of adjacent pairs.
