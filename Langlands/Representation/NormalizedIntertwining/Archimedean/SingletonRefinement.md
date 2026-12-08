# Block radical coordinates read in singleton coordinates

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonRefinement`. For a
block shape `A` of `N`, `singletons N` is the shape with `N` blocks of size one, whose radical
is the upper unipotent group.

- `liftPattern A P` is the pattern of entries `(p, q)` lying in the upper blocks of `P`;
  `liftEntryEquiv A P` identifies the scalar coordinates of `P` with those of `liftPattern A P`;
  `scalarRadicalPattern_eq_lift`: a pattern point of `A` is the singleton pattern point with the
  reindexed coordinates. `singleton_scalarRadicalPattern_apply` gives the entries of a singleton
  pattern point.
- `sameBlockPattern A` is the pattern of entries `p < q` in the same block of `A`;
  `BlockUnipotentEntries A` are the strictly upper entries of the blocks, `blockUnipotent A z`
  the block diagonal unitriangular Levi element with entries `z`, and
  `leviEmbedding_blockUnipotent` identifies its embedding with the singleton pattern point of
  `sameBlockPattern A`.
- `map_blockUnipotent_mul_radical`: let `μ` be an additive Haar measure on `F`, used for every
  scalar coordinate, and let `GL_N(F)` carry its Borel σ-algebra. The product measure
  `μ^{dim} ⊗ μ^{dim}` on `BlockUnipotentEntries A` and on the radical coordinates of `A`, carried
  into `GL_N(F)` by `(z, x) ↦ ι_A(blockUnipotent A z) · u_A(x)`, is the singleton entry measure
  `(singletons N).radicalEntryMeasure F μ` of the upper unipotent group, carried into `GL_N(F)`
  by its inclusion. It follows from the Library's `measurePreserving_radicalEntryPattern_mul`
  for the singleton shape and the complementary patterns `sameBlockPattern A` and
  `liftPattern A ⊤`; that theorem needs the translation invariance of `μ` (for the shape
  `(2, 1)` of `GL_3(ℝ)` and `μ` uniform on `{−1, 1}` the formula fails: the image has entry
  `(1, 3)` in `{−2, 0, 2}`, the singleton entry measure in `{−1, 1}`).
