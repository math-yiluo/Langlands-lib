# One growth exponent for the `K`-finite functions of a block induction

Let `F = ℝ` or `ℂ` (an `RCLike` field), `B` a block shape of `N` with blocks of
sizes `n_1, …, n_m`, and `π = (π_1, …, π_m)` irreducible admissible blocks. The
main result `exists_uniform_inducedGrowth` assumes
`BlockUniformModerateGrowthFor F`, defined in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`.
That hypothesis says that each irreducible admissible block has one exponent
`r` with `|v(g)| ≤ C_v ‖g‖_H^r` for all its `K`-finite functions `v`. Here
`‖g‖_H = max(1, ‖g‖, ‖g⁻¹‖)` is `unitHeight`. The theorem gives one exponent
`c₀` such that every `K`-finite function `f` of the block induction
`I(π, s)`, for every `s ∈ ℂ^m`, satisfies

`|f(m u k)| ≤ C_f ∏_i |det m_i|^{Re s_i + ρ_i} ‖m‖_H^{c₀}`

for `m` in the block Levi, `u` in the unipotent radical and `k ∈ K`. Here
`‖m‖_H` is the height of the block diagonal matrix of `m`, and `ρ_i` is
`blockHalfExponent`. The constant `C_f` depends on `f` and `s`. The exponent
`c₀` depends on neither.

## Auxiliary results

- `partialEval i m`: the linear map sending a function of `(x_j)_j` to the
  function of the `i`-th variable obtained by fixing the other variables to
  those of `m`. `partialEval_product` computes it on a product
  `∏_j v_j(m_j)`.
- `exists_partialEval_le` and `exists_partialEval_le_of_finiteDimensional`:
  `leviProduct π` is the span of the products `∏_j v_j(m_j)` with
  `v_j ∈ π_j`. The partial evaluations in block `i` of the functions of a
  finite-dimensional subspace of `leviProduct π` lie in one
  finite-dimensional subspace of the space of `π_i`. The proof writes each
  function as a finite sum of products.
- `PrincipalSeries.normalizedDeterminantAbs_eq_one`, `PrincipalSeries.inducingCharacter_mul_unitary`,
  `PrincipalSeries.leviEmbedding_mem_unitaryCompact`, `isCompact_unitaryCompact_set`,
  `update_one_mem_unitaryCompact`: unitary matrices have
  `|det| = 1`, so the inducing character `χ_s` is invariant under unitary
  blocks; block diagonal matrices of unitary blocks are unitary; `K` is
  compact.
- `norm_block_le_norm_leviEmbedding`, `unitHeight_le_unitHeight_leviEmbedding`,
  `prod_unitHeight_le`: the operator norm and height of a block are bounded by
  those of the block diagonal matrix, so
  `∏_i ‖m_i‖_H^{r_i} ≤ ‖m‖_H^{∑ r_i}`.
- `norm_inducingCharacter`: `|χ_s(m)| = ∏_i |det m_i|^{Re s_i + ρ_i}`.
- `compactRestriction_apply'`: the compact picture of `f` at `k` is
  `m ↦ χ_s(m)⁻¹ f(m k)`. `leviSlice s` is the same operation on arbitrary
  functions on `GL_N(F)`, as a linear map.
- `exists_compactRestriction_le`: the compact pictures of a `K`-finite `f` at
  all `k ∈ K` lie in one finite-dimensional subspace of `leviProduct π`. It
  is the image under `leviSlice s` of the span of the `K`-translates of `f`,
  which is finite-dimensional because `f` is `K`-finite.
- `rightTranslation_partialEval_compactRestriction` and
  `exists_partialEval_compactRestriction_le`: right translation of a partial
  evaluation in block `i` by `k₁ ∈ K_{n_i}` is again a partial evaluation of
  a compact picture, at `L(1, …, k₁, …, 1) k`. Hence the span `U_i` of all
  partial evaluations in block `i` of all compact pictures of `f` is
  finite-dimensional and stable under `K_{n_i}`. Its elements are therefore
  `K`-finite functions of `π_i`.

## Proof of the growth bound

`exists_slice_bound` fixes the exponents `r_i` given by the hypothesis for
`π_i`. They do not depend on `s` or `f`. For given `s` and `f`, every function
of `U_i` is bounded by a multiple of `‖x‖_H^{r_i}`. `exists_weighted_bound`
(`CompositionEvaluation`) gives points `p_i(a)` and a constant `C_i` with
`|u(x)| ≤ C_i ‖x‖_H^{r_i} ∑_a |u(p_i(a))|` on `U_i`. Then
`exists_product_bound` applies to the set of compact pictures of `f`, and
gives

`|cr(f)(k)(m)| ≤ K₀ ∏_i ‖m_i‖_H^{r_i} ∑_b |cr(f)(k)(P_b)|`

for finitely many fixed Levi points `P_b`. The sum on the right is a continuous
function of `k`, through `k ↦ χ_s(P_b)⁻¹ f(P_b k)`, so it is bounded on the
compact group `K`.

`exists_uniform_inducedGrowth` takes `c₀ = ∑_i r_i`. An element `m u` of the
parabolic has Levi projection `m`, so `f(m u k) = χ_s(m) cr(f)(k)(m)` by
`apply_parabolic_mul_unitary` (`CompactRestriction`). The claim follows from
the slice bound, `norm_inducingCharacter` and `prod_unitHeight_le`.
