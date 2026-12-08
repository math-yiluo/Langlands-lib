# The Levi product transform maps the Borel induction into the block induction

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInduced`.

Notation as in `LeviBlockRestriction`: `B` is a block shape of `N` with blocks of sizes
`N_1, …, N_m`, Levi `M = ∏_i GL_{N_i}(F)`, block embedding `ι`, `K = unitaryCompact F N`,
`K_i = unitaryCompact F N_i`, and `slice B s f g (m) = δ_s(m)⁻¹ f(ι(m) g)`. The singleton blocks
`πt` of `N` carry characters `χ̃_p` of `GL_1(F)`, in the sense that `v(g) = χ̃_p(g) v(1)` for the
K-finite vectors `v` of `πt p` (hypothesis `hχt`), with `χ̃_{(l,c)}(x) = χ_{l,c}(x)` (hypothesis
`hχχ`); the singleton parameter is `s̃_{(l,c)} = s_l`. Write `PS_i` for the principal series
`principalSeries F N_i (χ i)` of `GL_{N_i}(F)` and `Q = leviDistributionTransform B D c ν` for
the Levi product transform of the distribution transforms
`T_i = distributionTransform F (D i) (c i) (ν i)` of the blocks.

The module proves that `Q` maps the K-finite functions `I(πt, s̃)_K` of the Borel induction into
the K-finite functions `I(π, s)_K` of the block induction when each `T_i` maps the `K_i`-finite
functions of `PS_i` into the K-finite functions of the block `π_i`. This is the "into" half of
the Library proposition `InducedDistributionQuotientFor`: inducing the quotient maps
`T_i : PS_i → π_i` in stages, through `Ind_B^G = Ind_P^G Ind_{B∩M}^M`.

## Main statements

The Borel subgroup of the Levi.

- `inducingCharacter_eq_one_of_upperUnipotent s hu`: `δ_s(u) = 1` when every block `u_j` is upper
  unipotent.
- `slice_diagonal_unipotent_mul hχt s hf g e hu x`: for `f ∈ I(πt, s̃)_K`, a Levi element
  `d = (diag(e_j))_j` with diagonal blocks and `u` with upper unipotent blocks,
  `slice B s f g (d u x) = (δ_s(d)⁻¹ · χ̃(ẽ)) · slice B s f g (x)`, where `ẽ` is the diagonal
  element of `GL_N(F)` with entries `e_j` and `χ̃(ẽ)` is the character of the Borel induction at
  `ẽ` (`characterInducingMultiplier`).
- `exists_slice_update_eq hχt s hf hκ m i`: for `f ∈ I(πt, s̃)_K`, `κ ∈ K`, a Levi element `m` and
  a block `i`, there are `c ∈ ℂ` and `κ' ∈ K` with
  `slice B s f κ (m with m_i replaced by x) = c · slice B s f κ' (x at i)` for all
  `x ∈ GL_{N_i}(F)`.

The spans of the block restrictions of slices.

- `blockSliceSpan B s f i`: the span of the functions `x ↦ slice B s f κ (x at i)` on
  `GL_{N_i}(F)`, `κ ∈ K`.
- `finiteDimensional_blockSliceSpan s hf i`: it is finite-dimensional when `f` is K-finite.
- `blockSliceSpan_le_kFiniteFunctions hχt hχχ s hf i`: for `f ∈ I(πt, s̃)_K` it consists of
  `K_i`-finite functions of `PS_i`.
- `exists_slice_eq_sum_prod hχt hχχ s hf hκ`: for `f ∈ I(πt, s̃)_K` and `κ ∈ K` there are a finite
  type `T`, coefficients `a_t` and `K_i`-finite functions `w_{t,i}` of `PS_i` with
  `slice B s f κ (m) = ∑_t a_t ∏_i w_{t,i}(m_i)` for every `m`.

Slices of functions invariant under the unipotent radical.

- `leviProduct_mul_right hφ m₀`: `π_1 ⊗ ⋯ ⊗ π_m` (the Library's `leviProduct π`) is stable under
  right translation by Levi elements.
- `slice_unipotent_levi_mul s hU hu m₀ k`: for `φ` invariant under left translation by the
  unipotent radical `U_B` of the block parabolic and `u ∈ U_B`,
  `slice B s φ (u ι(m₀) k) = δ_s(m₀) · (m ↦ slice B s φ k (m m₀))`.
- `iteratedRightDerivative_mem_inducedKFinite hf Xs`: iterated right derivatives of functions of
  `I(π, s)_K` stay in `I(π, s)_K`.

The transform.

- `slice_leviDistributionTransform_eq_sum_prod` applies the block distributions to the
  individual factors of a finite product expansion of a compact slice.
- `slice_leviDistributionTransform_mem D c ν χt χ hD hν hT hχt hχχ s hf hκ`: under the
  hypotheses `hD` (the words `D i j` consist of skew-Hermitian matrices), `hν` (the measures
  `ν i j` are finite) and `hT` (`T_i` maps the `K_i`-finite functions of `PS_i` into the K-finite
  functions of `π_i`), for `f ∈ I(πt, s̃)_K` and `κ ∈ K` the slice `slice B s (Q f) κ` lies in
  `π_1 ⊗ ⋯ ⊗ π_m`.
- `leviDistributionTransform_mem_covariantFunctions … hf`: under the same hypotheses `Q f` lies
  in the covariant functions `covariantFunctions π s`.
- `leviDistributionTransform_mem_inducedKFinite … hf`: under the same hypotheses
  `Q f ∈ I(π, s)_K` and `R(X)(Q f) = Q(R(X) f)` for every `X ∈ 𝔤𝔩_N(F)`. This is the first
  conjunct of the conclusion of `InducedDistributionQuotientFor`, for the characters `χ̃`.

## Proofs

`slice_diagonal_unipotent_mul`. The embedding of `d` is the diagonal element `ẽ` of the
singleton Levi (the Library's `Jacquet.leviEmbedding_diagonalUnits`), and the embedding of `u` is
upper unipotent (`leviEmbedding_mem_upperUnipotent`, module `LeviWeightBound`), so it lies in the unipotent radical of the
Borel subgroup. The character covariance of K-finite induced functions
(`inducedKFinite_character_covariance`) moves `ẽ` out of `f` with the factor `χ̃(ẽ)`, and the
left invariance of `f` under the unipotent radical removes `ι(u)`. Since `δ_s` is multiplicative
and `δ_s(u) = 1`, the remaining factor `δ_s(d)⁻¹ δ_s(x)⁻¹` splits as stated.

`exists_slice_update_eq`. Each block of `m` has an Iwasawa decomposition
`m_j = diag(a_j) u_j k_j` with `k_j ∈ K_j` (the Library's
`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`). Replace the
three factors at the block `i` by `1`; call the resulting Levi elements `d`, `u'` and `k'`. Then
`m with m_i replaced by x` equals `d u' (x at i) k'`, because the blocks other than `i` are
unchanged and the block `i` is `1 · 1 · x · 1`. Right multiplication by the compact Levi element
`k'` moves the base point of the slice to `κ' = ι(k') κ ∈ K` (`slice_mul_unitary`), and
`slice_diagonal_unipotent_mul` removes `d u'` with the constant `c = δ_s(d)⁻¹ χ̃(ẽ)`.

`finiteDimensional_blockSliceSpan`. The generator at `κ` is the image of the right translate
`R(κ) f` under the linear map `φ ↦ (x ↦ slice B s φ 1 (x at i))` (`slice_rightTranslation_one`).
Hence the span lies in the image of the span of the `K`-translates of `f`, which is
finite-dimensional by K-finiteness of `f`.

`blockSliceSpan_le_kFiniteFunctions`. Each generator lies in `PS_i` by
`slice_mulSingle_mem_principalSeries`. Its right translate by `k_i ∈ K_i` is the generator at
`ι(k_i at i) κ ∈ K` (`slice_mul_unitary`, since `(x at i)(k_i at i) = (x k_i) at i`), so the span
of its `K_i`-translates lies in `blockSliceSpan`, which is finite-dimensional. The generators are
therefore `K_i`-finite functions of `PS_i`, and so is their span.

`exists_slice_eq_sum_prod`. By `exists_slice_update_eq`, each partial function
`x ↦ slice B s f κ (m with m_i replaced by x)` is a multiple of a generator of
`blockSliceSpan B s f i`. These spans are finite-dimensional, so `exists_sum_prod_of_separately_mem`
(module `GridInterpolation`) writes the slice as a finite sum of products of functions in them,
and `blockSliceSpan_le_kFiniteFunctions` places the factors in the `K_i`-finite functions of
`PS_i`.

`leviProduct_mul_right`. Right translation by `m₀` is linear and sends the product
`m ↦ ∏_i v_i(m_i)` to the product of the right translates `R(m₀_i) v_i`, which lie in the spaces
of the blocks (the `translate` field of `Block`).

`slice_unipotent_levi_mul`. `ι(m) u ι(m₀) k = u' ι(m m₀) k` with `u' = ι(m) u ι(m)⁻¹ ∈ U_B`
(the Library's `levi_conj_mem_unipotentSubgroup`); invariance under `u'` and
`δ_s(m)⁻¹ = δ_s(m₀) δ_s(m m₀)⁻¹` give the identity.

`iteratedRightDerivative_mem_inducedKFinite`. Induction on the word, using
`rightDerivative_mem_inducedKFinite` (module `LeviMajorantBound`).

`slice_leviDistributionTransform_mem`. Write `slice B s f κ (m) = ∑_t a_t ∏_i w_{t,i}(m_i)` by
`exists_slice_eq_sum_prod`. Let `t = sliceExponent B s` and let `h` be the right translate by `κ`
of the flat section `(blockFlatWeight F B).flat t f`. Then `h` is smooth and
`h(ι(m)) = slice B s f κ (m)` by `slice_eq_flat`. The product formula
`leviDistributionTransform_leviEmbedding` (module `LeviProductFormula`) gives
`(Q h)(ι(m)) = ∑_t a_t ∏_i (T_i w_{t,i})(m_i)`. On the other hand `Q` commutes with right
translations and with the flat section (`leviDistributionTransform_rightTranslation` and
`leviDistributionTransform_flat`, module `LeviTransformFlat`), so `Q h` is the right translate by
`κ` of the flat section of `Q f`, and `(Q h)(ι(m)) = slice B s (Q f) κ (m)` by `slice_eq_flat`
again. By `hT` each `T_i w_{t,i}` lies in the space of `π_i`, so every summand is a multiple of a
generator of `π_1 ⊗ ⋯ ⊗ π_m`.

`leviDistributionTransform_mem_covariantFunctions`. The unipotent radical `U_B` lies in the upper
unipotent group, which is the unipotent radical of the Borel subgroup
(`unipotentSubgroup_le_upperUnipotent`, `singletons_unipotentSubgroup`), so `f` is left
`U_B`-invariant and so is `Q f` (`leviDistributionTransform_unipotent_mul`, module
`LeviTransformInvariance`). For the slices, write `g = u ι(m₀) k` with `u ∈ U_B` and `k ∈ K`
(`exists_unipotent_mul_levi_mul_compact`, module `CompactRestriction`); by
`slice_unipotent_levi_mul` the slice at `g` is a multiple of the right translate by `m₀` of the
slice at `k`, which lies in `π_1 ⊗ ⋯ ⊗ π_m` by `slice_leviDistributionTransform_mem` and
`leviProduct_mul_right`.

`leviDistributionTransform_mem_inducedKFinite`. `Q f` is smooth and commutes with right
derivatives (`leviDistributionTransform_smooth`, module `LeviTransformSmooth`), so its iterated
right derivative along a word `Xs` is `Q` of the iterated right derivative of `f`
(`iteratedRightDerivative_leviDistributionTransform`), which lies in `I(πt, s̃)_K`; the previous
statement puts it in `covariantFunctions π s`. K-finiteness of `Q f` is
`leviDistributionTransform_mem_kFiniteVectors`.
