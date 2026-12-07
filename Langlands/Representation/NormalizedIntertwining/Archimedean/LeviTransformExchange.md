# The Levi product transform under the intertwining integral

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformExchange`.

Let `F` be `ℝ` or `ℂ` with its Borel σ-algebra, `μ` an additive Haar measure on `F`, `B` a block
shape of `N` and `σ` a permutation of its blocks. Write `w = weylRepresentative F B σ`,
`σB = permutedShape B σ`, and `n(x) = inversionRadical F B σ x` for `x` in the coordinates of
`N_σ`, which carry the product measure `dx` of `μ`. For a function `f` on `GL_N(F)`, write
`T f(h) = ∫_x f(w⁻¹ n(x) h) dx`.

For every block `i` let `D_i(a)`, `c_i(a)` and `ν_i(a)` (`a < r_i`) be words in `𝔤𝔩_{n_i}(F)`,
complex numbers and measures on `K_{n_i} = O(n_i)` or `U(n_i)`, with the Borel σ-algebra. The Levi
product transform of the module `InducedDistributionQuotient` is

`Q f(g) = ∑_j (∏_i c_i(j_i)) ∫_{K_M} R(D_j)(R(g) f)(k) d(⊗_i ν_i(j_i))(k)`,

where `j` runs over the families of indices `j_i < r_i`, `D_j = leviWord B (i ↦ D_i(j_i))` and
`k = (k_i)` is embedded block diagonally. `R(D)` is the iterated right derivative along `D`,
`R(g)` is right translation, and `G_D = leviSupMajorant F B D f` is the block Levi majorant
`G_D(h) = sup_{y ∈ K_M} |R(D)(R(h) f)(y)|` of the module `RightDerivativeCalculus`.

The theorem of the module computes the intertwining integral of `Q f`. It is the transform `Q'`
of `σB` with the permuted data `(D, c, ν)(σ⁻¹ i)`, applied to `T f`. The proof exchanges the
integrals over `N_σ` and `K_M`, applies the identity for one word of the module
`ExchangeIdentity`, and moves `K_M` and the words to `σB` by conjugation with `w`.

## Main statements

- `mem_compactLeviDirections_of_mem_leviWord B hD`: if every word `D_i` consists of
  skew-Hermitian matrices, the letters of `leviWord B D` are directions of `K_M`
  (`compactLeviDirections B`).
- `leviEmbedding_mem_compactLevi B k`: the block-diagonal embedding of `k ∈ ∏_i K_{n_i}` lies in
  `compactLevi F B`.
- `continuous_leviEmbedding_unitaryCompact B`: this embedding is continuous.
- `secondCountableTopology_unitaryCompact n`: `K_n` is second countable. This is the Library's
  `Langlands.LinearLieGroup.secondCountableTopology_subgroup` for the subgroup `K_n` of
  `GL_n(F)`.
- `leviDistributionTransform_intertwining μ B σ D c ν hν hD hf hT hL hint g`. Hypotheses: the
  measures `ν_i(a)` are finite, the letters of the words `D_i(a)` are skew-Hermitian, `f` and
  `T f` are smooth, and every word `D_j` has length at most `L`. Moreover, for every word `D'` of
  length at most `L` in the directions of `K_M` and every `g`, `x ↦ G_{D'}(w⁻¹ n(x) g)` is
  integrable. Then for every `g`, `x ↦ Q f(w⁻¹ n(x) g)` is integrable and

  `∫_x Q f(w⁻¹ n(x) g) dx = Q'(T f)(g)`,

  where `Q' = leviDistributionTransform σB (i ↦ D (σ⁻¹ i)) (i ↦ c (σ⁻¹ i)) (i ↦ ν (σ⁻¹ i))`.

## Proof

For each index family `j`, let `Φ_j(x, k) = R(D_j)(R(w⁻¹ n(x) g) f)(emb k)`. It is continuous in
`(x, k)`, by the joint continuity `continuous_iteratedRightDerivative_rightTranslation` of the
module `RightDerivativeCalculus`, the continuity of `x ↦ n(x)` (`continuous_inversionRadical`)
and that of the block embedding. The spaces of `x` and of `k` are second countable, so `Φ_j` is
measurable for the product σ-algebra. Since `emb k ∈ K_M`, `|Φ_j(x, k)| ≤ G_{D_j}(w⁻¹ n(x) g)`.
The right side is integrable in `x` by hypothesis, so it is integrable on the product with the
finite measure `⊗_i ν_i(j_i)` (`Integrable.comp_fst`). Hence `Φ_j` is integrable on the product.

Integrability: `Q f(w⁻¹ n(x) g)` is by definition the finite sum over `j` of
`(∏_i c_i(j_i)) ∫_k Φ_j(x, k)`. Each summand is integrable in `x`
(`Integrable.integral_prod_left`).

The identity: the integral of the sum is the sum of the integrals. For each `j`, Fubini
(`integral_integral_swap`) gives `∫_x ∫_k Φ_j = ∫_k ∫_x Φ_j`. For fixed `k`, the exchange identity
`integral_iteratedRightDerivative_rightTranslation` of the module `ExchangeIdentity`, at
`y = emb k ∈ K_M` and with the integrability hypothesis, gives

`∫_x Φ_j(x, k) dx = R(w D_j w⁻¹)(R(g) T f)(w · emb k · w⁻¹)`.

By `iteratedRightDerivative_map_leviWord` (module `LeviWordReorder`), applied to the smooth
function `R(g) T f`, the word `w D_j w⁻¹` may be replaced by
`leviWord σB (i ↦ D_{σ⁻¹ i}(j_{σ⁻¹ i}))`. By `weylRepresentative_conj_leviEmbedding` (module
`LeviConjugationMeasure`), `w · emb_B(k) · w⁻¹ = emb_{σB}(i ↦ k_{σ⁻¹ i})`.

The map `k' ↦ k` with `k_{σ⁻¹ i} = k'_i`, from `∏_i K_{n_{σ⁻¹ i}}` to `∏_i K_{n_i}`, is
`MeasurableEquiv.piCongrLeft`. It carries `⊗_i ν_{σ⁻¹ i}(j_{σ⁻¹ i})` to `⊗_i ν_i(j_i)`
(`measurePreserving_piCongrLeft`; finite measures are σ-finite). This change of variables turns
the integral over `k` into the integral of
`R(leviWord σB (i ↦ D_{σ⁻¹ i}(j_{σ⁻¹ i})))(R(g) T f)(emb_{σB} k')` against
`⊗_i ν_{σ⁻¹ i}(j_{σ⁻¹ i})`. This is the summand of `Q'(T f)(g)` at the index family
`j' = j ∘ σ⁻¹`, apart from the coefficient. The coefficients agree: `∏_i c_i(j_i)` equals
`∏_i c_{σ⁻¹ i}(j_{σ⁻¹ i})` (`Equiv.prod_comp`). Finally, `j ↦ j ∘ σ⁻¹` is a bijection between
the index families of `B` and of `σB` (`Equiv.piCongrLeft'`), so the two sums agree
(`Fintype.sum_equiv`).
