# Levi conjugation of radical pattern coordinates over `ℝ` and `ℂ`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationScaling`.

- `orderedBlockScale A m i j = ‖det m_i‖^{d n_j} / ‖det m_j‖^{d n_i}` (as a nonnegative real),
  `n_i` the block sizes of the shape `A` and `d = dim_ℝ F`: the factor by which
  `X ↦ m_i⁻¹ X m_j` scales Haar measure on the `(i, j)` block.
- `blockMeasure_map_inverseAction`: for an additive Haar measure `μ` on `F`, the product over a
  pattern `P` of the block entry measures `A.radicalBlockEntryMeasure F μ` is multiplied by `∏_{(i,j) ∈ P} orderedBlockScale A m i j` under the blockwise action
  `X_{ij} ↦ m_i⁻¹ X_{ij} m_j` (`RectangularScaling.map_mulMulReal_addHaar` on each block).
- `leviAction_radicalPattern_inv`: in block coordinates, conjugation of a pattern point by the
  Levi element `m⁻¹` is that blockwise action.
- `lintegral_conjPatternPoint`: let `μ` be an additive Haar measure on `F` and `GL_n(F)` carry
  its Borel σ-algebra. If `g L g⁻¹` is the Levi element `ι_A(m')`, then for every measurable
  `f ≥ 0` on `GL_n(F)`, with `X(x)` the point of a pattern `P` of `A` and `x` distributed by
  `μ^{dim}`, `∫⁻ f(L⁻¹ g⁻¹ X(x) g L) dx = ∏_{(i,j) ∈ P} orderedBlockScale A m' i j ·
  ∫⁻ f(g⁻¹ X(x) g) dx`.
