# The entry Haar measure of `N_N` in two-block coordinates

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockUnipotentMeasure`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockUnipotentMeasure`. It states no `Prop`-valued
statement. `N_m` is the upper unipotent group of `GL_m(ℂ)` with its Borel σ-algebra, and
`entryHaar μ m` the product of a Haar measure `μ` of `ℂ` over the strictly upper entries
(`ComplexJacquetUnipotentMeasure.entryHaar`).

- `splitIndex`, `joinIndex`, `indexEquiv`: the strictly upper positions of `N_(r+t+2)` split, in the
  block coordinates `(t + 1, r + 1)`, into those of the first block, those of the second block and
  the rectangular block, indexed by (column, row).
- `columnMeasure μ r t` is the product measure on `Fin (r+1) → Fin (t+1) → ℂ` (the columns of a
  `(t+1) × (r+1)` matrix). `measurePreserving_curry`, `measurePreserving_curry_symm`: currying a
  finite product measure is measure preserving (checked on boxes with `Measure.pi_eq`).
- `blockCoordinates r t : N_(r+t+2) ≃ᵐ N_(t+1) × (N_(r+1) × columns)` is the composite of the entry
  coordinates, the index equivalence, `MeasurableEquiv.sumPiEquivProdPi` and currying;
  `blockCoordinates_symm` and `measurePreserving_blockCoordinates`: it carries the entry Haar
  measure to `entryHaar μ (t+1) × (entryHaar μ (r+1) × columnMeasure μ r t)`.
- `measurePreserving_unipotent_mulVec`: an upper unipotent matrix preserves the product measure on
  `ℂ^m` (its determinant is `1`; `ComplexPartialJacquet.map_vecMulEquiv`).
- `shearEquiv`: `(A, D, X) ↦ (A, D, A·X)` on the columns; `measurePreserving_shearEquiv` by
  `MeasurePreserving.skew_product`.
- `blockElement A D X = blockCoordinates⁻¹(A, D, A·X)`; `integral_eq_integral_blockElement`
  (**Fubini on `N_N`**): for `F` integrable for the entry Haar measure,
  `∫_{N_N} F = ∫_X ∫_{(A, D)} F(blockElement A D X) d(entryHaar μ (t+1) × entryHaar μ (r+1)) dX`.
- `columnsMatrix X` is the matrix with columns `X`; `blockElement_val`: in the coordinates
  `(t + 1, r + 1)`, `blockElement A D X = [[A, A · columnsMatrix X], [0, D]]`, that is
  `diag(A, D) u'(columnsMatrix X)`.

The decomposition `N = (N_(t+1) × N_(r+1)) ⋉ U'` with Haar measure the product of Haar measures is
standard; the formalization through entry coordinates is internal.
