# Haar measure of `GL_N(F)` in Borel coordinates refined by a block shape

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.BorelBlockIwasawa`, for an
`RCLike` field `F`. `GL_N(F)` and `F^×` carry their Borel σ-algebras.

- `Stages.isCompact_unitaryCompact'`: `K = unitaryCompact F N` is compact.
- `upperRadicalMeasure μ`: for a measure `μ` on `F`, the entry measure `μ^{N(N-1)/2}` of the
  upper unipotent group (the radical of the singleton shape). Its image in `GL_N(F)` is the image
  of the entry measure of the singleton shape (`map_upperRadicalMeasure_val`, for every `μ`).
  For an additive Haar measure `μ` on `F` it is a Haar measure (`upperRadicalMeasure_isHaar`).
- `exists_upperTriangular_mul_unitaryCompact`: every `g` is `b k` with `b` upper triangular and
  `k ∈ K`, from the Library's `PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`.
- `exists_lintegral_eq_borel_blocks` (**main result**): for a Haar measure `μG` on `GL_N(F)`,
  an s-finite Haar measure `μD` on the diagonal units `(Fˣ)^N`, an additive Haar measure `μ` on
  `F` (used for every scalar coordinate) and a Haar measure `μK` on `K`, there is `c > 0` such
  that for every block shape `A` and every measurable `f ≥ 0`
  `∫ f dμG = c ∫_d ∫_z ∫_x ∫_K f(diag(d) · ι_A(n_A(z)) · u_A(x) · k)` (`d` for `μD`, `z` and `x`
  for the products of `μ`, `k` for `μK`),
  where `n_A(z)` is the block diagonal unitriangular element with entries `z`
  (`SingletonRefinement.blockUnipotent`) and `u_A(x)` the radical point of `A` with entries `x`.
  The constant does not depend on `A`.

The proof applies `Langlands.CompactFactorization.exists_pos_eq_smul_map_mul_prod` (module
`Langlands.Analysis.Local.CompactFactorizationHaar`) to the closed upper triangular subgroup and `K`, with the Haar measure of the triangular group
given by `TriangularCoordinates.triangularCoordinates_map_isHaar`. The constant is fixed before
the shape is chosen: the shape enters only through
`SingletonRefinement.map_blockUnipotent_mul_radical`, which rewrites the entry measure of the
upper unipotent group in the coordinates `(z, x)`.
