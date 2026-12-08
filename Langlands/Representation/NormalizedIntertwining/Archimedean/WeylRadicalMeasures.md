# Product measures for the radical coordinates in the Weyl exchange over `ℝ` and `ℂ`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.WeylRadicalMeasures`. For a
block shape `B` and a permutation `σ` of its blocks, with `w = w_σ` and `t = w_{σ⁻¹} w_σ`:

- `targetRadical F B σ = w⁻¹ U_{σB} w`, the radical of the parabolic `w⁻¹ P_{σB} w`, which has
  the Levi of `B`; `reverseRadical_map`: conjugation by `t⁻¹` carries the radical of the twice
  permuted shape `σ⁻¹(σB)` onto `U_B`.
- The three families of points: `commonRadicalPoint` (coordinates
  `CommonRadicalCoordinates B σ`, the blocks of `σB` kept in order by `σ⁻¹`), the points of the
  common radical `U_B ∩ w⁻¹ U_{σB} w` (`commonRadicalPoint_mem_source`,
  `commonRadicalPoint_mem_target`); `forwardRadicalPoint x = w⁻¹ n(x) w` with
  `n(x) = inversionRadical F B σ x`; `reverseRadicalPoint y = t⁻¹ n'(y) t` with `n'(y)` the
  inversion radical point of `σ⁻¹` for `σB`, in `U_B` (`reverseRadicalPoint_mem_source`). All
  three are measurable.
- `sourceRadicalMeasure B σ μ d` and `targetRadicalMeasure B σ μ d`: the measures `d · μ^{dim}`
  on the scalar coordinates carried to `U_B` (through the twice permuted shape and `t⁻¹`) and to
  `w⁻¹ U_{σB} w`.
- `map_complementaryScalarPatterns`: for an additive Haar measure `μ` on `F`, a scalar
  `d : ℝ≥0∞`, a shape `A`, an element `g` and a pattern `P`, let `a(z)` and `b(x)` be the
  `g`-conjugates of the scalar pattern points of the complement of `P` and of `P`. The image of
  `(d · μ^{dim}) ⊗ μ^{dim}`, with the factor `d` on the coordinates of the complement of `P`,
  under `(z, x) ↦ a(z) · b(x)` (and equally under `(z, x) ↦ b(x) · a(z)`) is the conjugated
  radical measure `d · μ^{dim}` of `A`, pushed into `GL_N(F)`. The proof uses the translation
  invariance of `μ` through the additive shear of the published pattern multiplication.
- For an additive Haar measure `μ` on `F` and `d : ℝ≥0∞`:
  `targetRadicalMeasure_map_common_mul_forward` and
  `targetRadicalMeasure_map_forward_mul_common`: the target radical measure, pushed along the
  inclusion of `w⁻¹ U_{σB} w` into `GL_N(F)`, is the image of the product of the measure
  `d · μ^{dim}` on the common coordinates and `μ^{dim}` on the forward coordinates under
  `(z, x) ↦ a(z) · (w⁻¹ n(x) w)` and under `(x, z) ↦ (w⁻¹ n(x) w) · a(z)`, where
  `a(z) = commonRadicalPoint B σ z`. `sourceRadicalMeasure_map_common_mul_reverse`: if the
  additive Haar measure `μ` is moreover invariant under negation, the source radical measure,
  pushed along the inclusion of `U_B` into `GL_N(F)`, is the image of `d · μ^{dim}` on the
  common coordinates times `μ^{dim}` on the coordinates of `N_{σ⁻¹}` under
  `(z, y) ↦ a(z) · (t⁻¹ n'(y) t)`.

The module follows the non-archimedean
`Langlands.Representation.NormalizedIntertwining.WeylRadicalMeasures`.
