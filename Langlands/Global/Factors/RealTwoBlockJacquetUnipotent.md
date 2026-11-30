# Block coordinates of the upper unipotent group of `GL_(r+t+2)(ℝ)`

Module `Langlands.Global.Factors.RealTwoBlockJacquetUnipotent`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. `upperStepHaar m a` is the image of the product of the self-dual measures
`realSelfDualMeasure a` on the strictly upper entries (`upperEntryCoordinates`). It is the measure of
the Jacquet integrals of `RealGodementAdditiveJacquet`. `swapBlockEquiv r t` lists a block of size
`t + 1` first (module `ArchimedeanTwoBlockOpenCell`).

## The chart

- `blockPairMap`, `blockPairMap_bijective`, `blockPairEquiv`: the strictly upper positions of an
  `(r+t+2) × (r+t+2)` matrix are those of the first exchanged block of size `t + 1`, those of the
  second of size `r + 1`, and the `(t+1) × (r+1)` rectangle between them.
- `blockChart : (N_(t+1) × N_(r+1)) × ℝ^((t+1)×(r+1)) ≃ᵐ N_(r+t+2)` joins two upper unipotent blocks
  `u₂`, `u₁` and a rectangle `Y`. `blockChart_entry`, `blockChart_submatrix`: in the exchanged
  coordinates it is the matrix `[[u₂, Y], [0, u₁]]`.
- `measurePreserving_blockChart`: it carries the product of the two entry measures and the product
  measure on the rectangle to `upperStepHaar (r + t + 1) a`. The entry measures are products over the
  entries, and the chart is a permutation of the entries.

## The chart and the open cell

- `weylLong_submatrix`, `weylLong_eq_leviEmbedding_mul`: the long Weyl element of `GL_N` is
  `diag(w_(r+1), w_(t+1)) · w`, with `w = openCellWeyl ℝ r t`.
- `chartRectangle u₂ X = u₂ X`. `openCellWeyl_mul_blockChart`, `weylLong_mul_blockChart`: for the
  chart point with rectangle `u₂ X`,
  `w_N · [[u₂, u₂ X], [0, u₁]] = diag(w_(r+1) u₁, w_(t+1) u₂) · w u'(X)`.

## The standard character

`superdiagonal_sum_blocks` splits the superdiagonal of an `N × N` matrix into the two blocks and the
corner of the rectangle. `standardCharacter_blockChart`: the standard character of the chart point is
`ψ(u₂) ψ(u₁) ψ_a(Y_(t,0))`.

## The shear and the Fubini formula

- `rectMeasure r t a`: the product of the self-dual measures on the rectangle coordinates.
- `chartRectangle_eq_toLin'`, `det_chartRectangle`, `measurePreserving_chartRectangle`: `X ↦ u₂ X` is
  the linear map of the Kronecker matrix `u₂ ⊗ I`. Its determinant is `det(u₂)^(r+1) = 1`, so it
  preserves every additive Haar measure (`Measure.map_linearMap_addHaar_eq_smul_addHaar`).
- `measurable_chartRectangle`, `shearChart`, `measurePreserving_shearChart`: the map
  `((u₂, u₁), X) ↦ [[u₂, u₂ X], [0, u₁]]` is measure preserving (`MeasurePreserving.skew_product`).
- `integral_upperStepHaar_eq_shearChart`: for `G` integrable on `N_(r+t+2)`, `G ∘ shearChart` is
  integrable. Its integral is the iterated integral with the rectangle `X` outside and the two blocks
  inside (`integral_prod_symm`).

The chart is the decomposition of the upper unipotent group of `GL_N` as the unipotent group of the
Levi subgroup of the exchanged parabolic times its unipotent radical. Together with Fubini, it gives
the direct `GL_N` factorization of the Jacquet integral in `RealTwoBlockJacquetChamber`. The content
is internal to the formalization and does not formalize a result of the literature.
