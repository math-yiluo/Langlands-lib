# Haar measure of a block Levi subgroup in Borel coordinates

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockIwasawa`.

- `exists_lintegral_eq_borel` and `exists_haar_eq_map_borel`: for a Haar measure `μG` on
  `GL_n(F)`, an s-finite Haar measure `μD` on `(Fˣ)^n`, an additive Haar measure `μ` on `F` and
  a Haar measure `μK` on `K = unitaryCompact F n`, the case of the singleton shape of
  `BorelBlockIwasawa.exists_lintegral_eq_borel_blocks`, as an integral formula
  `∫ f dμG = c ∫_d ∫_x ∫_K f(diag(d) n(x) k)` for measurable `f ≥ 0` and as an equality of
  measures, `μG = c · (μD ⊗ μ^{n(n-1)/2} ⊗ μK).map borelPoint` with `c > 0` and
  `borelPoint (d, x, k) = diag(d) n(x) k` (`continuous_borelPoint`).
- Regrouping of product measures of σ-finite factors: `piProdEquiv` (the dependent version of
  `MeasurableEquiv.arrowProdEquivProdArrow`) with `measurePreserving_piProdEquiv`, and
  `measurePreserving_piCurry_symm`.
- `blockDiagonalCoordinates A` reads diagonal coordinates block by block
  (`measurePreserving_blockDiagonalCoordinates`, for a σ-finite `μT` on `Fˣ`), and
  `leviEmbedding_blockDiagonal`: the block diagonal embedding of the blockwise diagonal matrices
  is the diagonal matrix.
- `leviCoordinates A` regroups `(d, z, j)` (diagonal entries, block unitriangular entries,
  compact elements of the blocks) into the Borel coordinates of the blocks, measure preserving
  for σ-finite measures `μT` on `Fˣ`, `μ` on `F` and `νK i` on the compact groups of the blocks
  (`measurePreserving_leviCoordinates`).
- `exists_lintegral_levi_eq`: for σ-finite Haar measures `μM i` on the blocks `GL_{n_i}(F)`, a
  σ-finite Haar measure `μT` on `Fˣ`, an additive Haar measure `μ` on `F` and Haar measures
  `νK i` on the compact groups of the blocks, there is `c > 0` with
  `∫ h d(∏ μM i) = c ∫_d ∫_z ∫_j h(i ↦ borelPoint(...))` for measurable `h ≥ 0` on the Levi
  (`d` for `μT^N`, `z` for `μ` on the block unitriangular entries, `j` for `∏ νK i`); the
  product of the block formulas, regrouped.
