# Weyl transport on the order-preserving upper blocks over `ℝ` and `ℂ`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.WeylRadicalTransport`.

- `scalarRadicalPattern B P x` is the upper unitriangular matrix of the block shape `B` whose
  upper blocks in the pattern `P` carry the scalar coordinates `x` and whose other upper blocks
  vanish (`B.radicalMatrix` of these blocks); `scalarRadicalPattern_eq_radicalPattern` identifies
  it with the Library's `radicalPattern` after grouping the coordinates by blocks.
- `signedNoninversionReindex B e` reindexes the coordinates of the blocks that a permutation `e`
  of the blocks keeps in order, from the source shape `B` to the permuted shape `B.permute e`,
  and multiplies each coordinate by the two Tits signs of its row and column.
- `titsLift_conj_scalarRadicalPattern`: conjugation by the Tits lift of `B.blockPermutation e`
  carries the point of the order-preserving pattern of `B` with coordinates `x` to the point of
  the corresponding pattern of `B.permute e` with coordinates `signedNoninversionReindex B e x`.
- `measurePreserving_signedNoninversionReindex`: for a σ-finite measure on `F` invariant under
  negation, the reindexing preserves the product measures.

The pattern predicates `sourceNoninversion` and `targetNoninversion` are those of the
non-archimedean `Langlands.Representation.NormalizedIntertwining.WeylRadicalTransport`, which
this module follows over `ℝ` and `ℂ`.
