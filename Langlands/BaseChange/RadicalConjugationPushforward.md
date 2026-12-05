# Haar measure under the commutator map of a block unipotent radical

Module `Langlands.BaseChange.RadicalConjugationPushforward`. It proves
`RadicalConjugationPushforwardStatement.{v}` for every block shape, by the theorem
`radicalConjugationPushforward`. The auxiliary declarations are in the namespace
`Langlands.BaseChange.RadicalDistance`.

## The result

Let `E` be a nonarchimedean local field, `B` a block shape of `n`, `U = B.unipotentSubgroup E`
the block upper unipotent radical with a Borel measurable structure and a Haar measure `μ`, and
`x ∈ B.Levi E` with `D_{G/M}(x) = relativeParabolicDiscriminant B E x ≠ 0`. Then
`u ↦ x⁻¹ u⁻¹ x u` (`twistedRadicalFibre 1 B x`) carries `μ` to
`|D_{G/M}(x)|_E^{-1/2} δ_P(x)^{1/2} μ`. The statement, its normalizations and its source
(Henniart–Lemaire 2011, II.4.5, formula (1)) are described in
`RadicalConjugationPushforwardStatement.md`. The proof below is the triangular change of
variables of section "The factor" there. It orders the block-entry coordinates by the
distance of the block entry from the diagonal and applies the general filtration theorem
`Langlands.HaarModulus.VectorFiltration.map_twistedConjugationMap_of_vectorFiltration`.

Throughout, `blk(a)` is the block `B.coordinateBlock a` of a matrix index `a`. The block
distance of a position `(a, b)` with `blk(a) < blk(b)` is `blk(b) - blk(a)`
(`blockDistance`); it lies between `1` and `B.length - 1`.

## The filtration

`DistanceSupported B r X` says that the matrix `X` vanishes at every position `(a, b)` with
`blk(b) ≤ blk(a) + r`. The step `distanceSubgroup B r` is the subgroup of the `g ∈ U` such
that `g - 1` is `DistanceSupported B r`. It is closed under products and inverses because
`gh - 1 = (g - 1)h + (h - 1)` and `g⁻¹ - 1 = -g⁻¹(g - 1)`, and multiplying a
`DistanceSupported B r` matrix by a block upper triangular one on either side keeps it
`DistanceSupported B r`.

- `distanceSubgroup_zero`: the step `0` is `U` (`mem_unipotentSubgroup_iff_distanceSupported`
  restates membership in `U` as `g - 1` vanishing on and below the diagonal blocks).
- `distanceSubgroup_length`: the step `B.length` is trivial, since every position has
  `blk(b) ≤ blk(a) + B.length`.
- `distanceSubgroup_succ_le`: the steps decrease.
- `leviEmbedding_inv_mem_normalizer`: the Levi point `x⁻¹` normalizes every step, because
  conjugation by a Levi point preserves the block pattern of a matrix
  (`linearAdjoint_leviEmbedding_apply_eq_zero`).

## Coordinates on a step

`Layer B r` is the set of positions `(a, b)` with `blk(b) = blk(a) + r + 1`, enumerated by
`layerEquiv B r : Layer B r ≃ Fin (layerDim B r)`. The coordinate map `layerCoord B r` sends
a matrix group element to its entries at these positions.

- `layerCoord_mul`: on `distanceSubgroup B r` it is additive. Indeed
  `gh = 1 + (g - 1) + (h - 1) + (g - 1)(h - 1)`, and the last product vanishes at block
  distance at most `2r + 1`, in particular at distance `r + 1`.
- `layerCoord_eq_zero_iff`: its kernel on `distanceSubgroup B r` is
  `distanceSubgroup B (r + 1)`.
- `layerMatrix B r w` is the matrix with entries `w` on `Layer B r` and zero entries elsewhere.
  `layerUnit B r w` is the group element `1 + layerMatrix B r w`. Its determinant is `1`
  (`det_one_add_layerMatrix`, as it is block upper triangular with identity diagonal blocks),
  so its inverse is its adjugate. It lies in `distanceSubgroup B r` (`layerUnit_mem`), and
  `layerCoord_layerUnit` shows `layerCoord B r (layerUnit B r w) = w`.
- `continuous_layerCoord` and `continuous_layerUnit` give continuity. With the continuous
  section `layerUnit`, the coordinate map is surjective and open
  (`Langlands.GroupScheme.Dynamic.GradedCoordinates.isOpenMap_of_continuous_section`).

## Conjugation on the coordinates

`layerConj B x r` is the linear map `w ↦` (entries of `x⁻¹ (layerMatrix B r w) x` on
`Layer B r`). `layerConj_layerCoord` shows that for every matrix group element `y`,
`layerCoord B r (x⁻¹ y x) = layerConj B x r (layerCoord B r y)`. The entries of `x⁻¹ Z x` in
block position `(i, j)` depend only on the entries of `Z` in the same block position, and
`y - 1` agrees with `layerMatrix B r (layerCoord B r y)` at all positions of block distance
`r + 1`. The step displacement is `layerDisplacement B x r = id - layerConj B x r`.

## The filtration theorem

`map_twistedConjugationMap_of_vectorFiltration` is applied with the group `GL_n(E)`, steps
`distanceSubgroup B r` for `r ≤ B.length`, normalizing element `g = x⁻¹` (as
`B.leviEmbedding E x⁻¹`), coordinates `layerCoord B r`, and linear equivalences
`D r = LinearMap.equivOfIsUnitDet` of `layerDisplacement B x r`. Its hypothesis on `D` is
`D r (q y) = q y - q (g y g⁻¹)`, which is `layerConj_layerCoord`. For
`α u = g u g⁻¹ = x⁻¹ u x` its conclusion concerns `u ↦ (α u)⁻¹ u = x⁻¹ u⁻¹ x u`. A Haar
measure of the step `0` is carried to

`∏_{r < B.length} distribHaarChar E (det D r)⁻¹`

times itself. The theorem also requires the step `0` to be closed and to be covered by
compact open subgroups. Closedness is `B.isClosed_unipotentSubgroup E`.
`exists_compact_openSubgroup` gives the compact open subgroups: it pulls back the compact
open subgroups of `Langlands.AllField.Parabolic.unipotentFiniteContainment` along
`B.unipotentAmbientEquivContinuous E`.

`map_twistedConjugationMap_of_eq_distanceSubgroup` restates the conclusion for any subgroup
equal to `distanceSubgroup B 0` with any Borel measurable structure. Here the factor is
written as `|det(twistedUpperRadicalOperator B 1 x)|_E⁻¹` (next section).

## The determinant

`displacementFiltrationFactor_eq` computes the factor. By
`HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue` each factor is
`|det(layerDisplacement B x r)|_E⁻¹`. `prod_det_layerDisplacement` shows that for
`M ≥ B.length`,

`∏_{r < M} det(layerDisplacement B x r) = det(twistedUpperRadicalOperator B 1 x)`.

Its proof works in coordinates indexed by `UpperBlockPosition B`, the positions strictly above
the diagonal blocks:

- `lowerUpperEquiv` identifies the strictly block lower matrices (the domain of
  `twistedUpperRadicalOperator`, in transposed coordinates) with functions on
  `UpperBlockPosition B`, by `X ↦ (p ↦ X p.2 p.1)`. Its inverse is the transpose of
  `upperMatrix`.
- `upperDisplacement B x`, the conjugate of `twistedUpperRadicalOperator B 1 x` by this
  equivalence, has the same determinant (`det_upperDisplacement`, by `LinearMap.det_conj`).
  It is `w ↦ w - ` (entries of `x⁻¹ (upperMatrix w) x` above the diagonal blocks)
  (`upperDisplacement_apply`).
- For positions `p = (a, b)` and `q = (c, d)`, its matrix has entry
  `δ_{pq} - (x⁻¹)_{ac} x_{db}` at `(p, q)` (`toMatrix'_upperDisplacement_apply`). This vanishes unless `p` and `q` have the same block
  distance (`toMatrix'_upperDisplacement_eq_zero`), so the matrix is block triangular for
  `blockDistance` (`blockTriangular_upperDisplacement`).
- Its diagonal block at block distance `r + 1` is the matrix of `layerDisplacement B x r`,
  reindexed by `layerEquiv B r` (`toMatrix'_layerDisplacement`, using `upperMatrix_single`
  and `layerMatrix_single`). Hence `det_layerDisplacement` equates their determinants.
- `Matrix.BlockTriangular.det` writes the determinant as the product of the diagonal blocks.
  `prod_range_det_toSquareBlock` reindexes this product by the distances `1, …, M`; the
  blocks of distances that do not occur are empty and have determinant `1`.

The determinant of `twistedUpperRadicalOperator B 1 x` is nonzero: it divides the twisted
relative discriminant by `twistedRelativeParabolicDiscriminant_eq_det_lower_mul_det_upper`,
and at `σ = 1` that discriminant is `D_{G/M}(x) ≠ 0` by
`twistedRelativeParabolicDiscriminant_one`. Hence every layer determinant is nonzero
(`det_layerDisplacement_ne_zero`, from the product formula with `M` larger than `r`), which
makes `D r` well defined.

## The main theorem

`radicalConjugationPushforward` checks that `twistedRadicalFibre 1 B x` equals the twisted
conjugation map of `x⁻¹` on `U` (both send `u` to `x⁻¹ u⁻¹ x u`, by
`coe_twistedRadicalFibre_one`). It then applies
`map_twistedConjugationMap_of_eq_distanceSubgroup` with `distanceSubgroup_zero`. Finally,
`inv_absolute_det_twistedUpperRadicalOperator` at `σ = 1` (with `isCyclicAlgebra_one`) and
`twistedRelativeParabolicDiscriminant_one` identify `|det(twistedUpperRadicalOperator B 1 x)|_E⁻¹`
with `|D_{G/M}(x)|_E^{-1/2} δ_P(x)^{1/2}`.
