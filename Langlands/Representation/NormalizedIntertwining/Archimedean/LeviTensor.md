# Product functions on a block Levi and blockwise operators

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`), `B` a block shape of `N` with sizes `N_1, …, N_r`, and
`M = B.Levi F = GL_{N_1}(F) × ⋯ × GL_{N_r}(F)`. This file is linear algebra on spaces of
complex functions on `M`: products of functions of one block variable, the operators acting
in one block variable, and the finiteness lemma behind the identification of the
`K_M`-finite vectors of `π_1 ⊗ ⋯ ⊗ π_r` with sums of products of `K_i`-finite vectors. It is
internal infrastructure, not a result of the literature: in Moeglin–Waldspurger (1989) and in
the usual treatment of induction in stages these identifications are used without comment.

## Definitions

- `prodFun w` is the function `m ↦ ∏ i, w_i(m_i)` on `M`, for functions
  `w_i : GL_{N_i}(F) → ℂ`.
- `leviSpan U` is the complex span of the `prodFun w` with `w_i ∈ U_i`, for subspaces
  `U_i` of the functions on `GL_{N_i}(F)`. `leviProduct_eq_leviSpan` shows that the Library's
  `leviProduct π` (the space of `π_1 ⊗ ⋯ ⊗ π_r` for blocks `π : Blocks F B`) is
  `leviSpan (fun i => (π i).space)`.
- `coordApply i A`, for a linear map `A` of the functions on `GL_{N_i}(F)`, is the linear map
  of the functions on `M` given by
  `(coordApply i A φ)(m) = A(t ↦ φ(m with m_i replaced by t))(m_i)`.
- `tensorOp L` (written `⊗_i L_i`) is the composite of the `coordApply i (L i)` over the
  indices `i` in increasing order (`List.finRange`).
- `spanOn B A S` is the span of the functions `m ↦ ∏_{i ∈ S} v_i(m_i)` with `v_i ∈ A_i`, for a
  finite set `S` of indices; for `S` the set of all indices it is `leviSpan A` by definition.
- `leviCompact F B` is the subgroup `K_M = ∏ i, K_i` of `M`, with `K_i` the maximal compact
  subgroup `unitaryCompact F N_i` of `GL_{N_i}(F)`.

## Statements

Products and their spans:

- `prodFun_mem_leviSpan`, `leviSpan_mono`, and `leviSpan_induction` (a property that holds on
  the products with factors in the `U_i` and is stable under `0`, sums and scalar multiples
  holds on `leviSpan U`).
- `prodFun_update`: the partial function `t ↦ prodFun w (m with m_i replaced by t)` equals
  `(∏_{j ≠ i} w_j(m_j)) • w_i`.
- `prodFun_translate`: `m ↦ prodFun w (m k)` is the product of the `t ↦ w_i(t k_i)`.
- `translate_mem_leviSpan`: if each `U_i` is stable under right translation by `k_i`, then
  `leviSpan U` is stable under right translation by `k`.
- `exists_partial_finiteDimensional`: for `φ ∈ leviSpan U` there are finite-dimensional
  subspaces `A_i ≤ U_i` containing every partial function `t ↦ φ(m with m_i replaced by t)`.

Blockwise operators:

- `coordApply_apply`, and `coordApply_prodFun`: `coordApply i A (prodFun w)` is the product
  with `w_i` replaced by `A w_i`.
- `listProd_coordApply_prodFun`: for a list `l` of indices without repetition, the composite of
  the `coordApply i (L i)` over `l` sends `prodFun w` to the product with factors `L_j w_j` for
  `j ∈ l` and `w_j` otherwise.
- `tensorOp_prodFun`: `tensorOp L (prodFun w) = prodFun (fun j => L_j w_j)`.
- `tensorOp_mem`: if `L_i` maps `U_i` into `U'_i` for every `i`, then `tensorOp L` maps
  `leviSpan U` into `leviSpan U'`.
- `tensorOp_eq_of_eqOn`: families `L`, `L'` that agree on every `U_i` give the same
  `tensorOp` on `leviSpan U`.
- `tensorOp_tensorOp_of_leftInverse`: if `L'_i ∘ L_i` is the identity on `U_i` for every `i`,
  then `tensorOp L' ∘ tensorOp L` is the identity on `leviSpan U`.
- `tensorOp_translate`: if each `L_i` commutes on `U_i` with right translation by `k_i`, then
  `tensorOp L` commutes on `leviSpan U` with right translation by `k`.

Interpolation:

- `exists_finset_eval_injective`: a finite-dimensional space `A` of functions `X → ℂ` has a
  finite set of points `s` such that the only `f ∈ A` vanishing on `s` is `0`.
- `exists_interpolation`: for such `A` there are a finite set `s` and functions `e_x ∈ A` with
  `f = ∑_{x ∈ s} f(x) e_x` for every `f ∈ A`.
- `mul_mem_spanOn`: for `a ∉ S`, `e ∈ A_a` and `ψ ∈ spanOn B A S`, the function
  `m ↦ ψ(m) e(m_a)` lies in `spanOn B A (insert a S)`.
- `mem_leviSpan_of_partial`: if every `A_i` is finite-dimensional and every partial function
  of `φ` in the `i`-th variable lies in `A_i`, then `φ ∈ leviSpan A`.

`K_M`-finite tensors:

- `exists_partial_finiteDimensional_of_le`: for a finite-dimensional subspace
  `V ≤ leviSpan U` there are finite-dimensional `A_i ≤ U_i` containing the partial functions of
  every element of `V`.
- `mem_leviSpan_kFinite`: if `φ ∈ leviProduct π` and the right translates
  `m ↦ φ(m k)`, `k ∈ K_M`, span a finite-dimensional space, then `φ` lies in
  `leviSpan (fun i => (π i).KFinite)`, the span of the products of `K_i`-finite vectors of
  the `π_i`.

## Proofs

`exists_partial_finiteDimensional`: by `leviSpan_induction`; a product has partial functions
in the line spanned by `w_i` (`prodFun_update`), and the spaces for a sum are the sums of the
spaces.

`listProd_coordApply_prodFun` is proved by induction on the list with `coordApply_prodFun`;
`tensorOp_prodFun` is the case of `List.finRange`. The statements `tensorOp_mem`,
`tensorOp_eq_of_eqOn`, `tensorOp_tensorOp_of_leftInverse` and `tensorOp_translate` reduce by
`leviSpan_induction` and linearity to products, where they follow from `tensorOp_prodFun`
(and `prodFun_translate`).

`exists_finset_eval_injective`: by induction on `n`, starting from a finite set `s` with
`dim(A ∩ {f : f|_s = 0}) ≤ n`. If some nonzero `f ∈ A` vanishes on `s`, adding a point `x` with
`f(x) ≠ 0` to `s` lowers this dimension strictly. `exists_interpolation`: evaluation on `s`
is an injective linear map `A → ℂ^s`; with a linear left inverse `g`
(`LinearMap.exists_leftInverse_of_injective`), `e_x = g(δ_x)` for `x ∈ s` and `e_x = 0`
otherwise.

`mem_leviSpan_of_partial`: for a finite set `S` of indices and `m₀ ∈ M`, let `φ_{S,m₀}` be
`m ↦ φ(m')` with `m'_i = m_i` for `i ∈ S` and `m'_i = (m₀)_i` otherwise. By induction on `S`,
`φ_{S,m₀} ∈ spanOn B A S` for every `m₀`. For `S = ∅` it is the constant `φ(m₀)`. For
`insert a S`, interpolating the partial function in the variable `a` with
`exists_interpolation (A a)` gives `φ_{insert a S, m₀}(m) = ∑_{x ∈ s} φ_{S, m₀[a ↦ x]}(m) e_x(m_a)`,
and `mul_mem_spanOn` applies to each term. Taking `S` the set of all indices and `m₀ = 1`
gives `φ`.

`exists_partial_finiteDimensional_of_le`: apply `exists_partial_finiteDimensional` to the
vectors of a basis of `V` and take the sums of the resulting spaces.

`mem_leviSpan_kFinite`: let `V` be the span of the right `K_M`-translates of `φ`. It is
finite-dimensional, contained in `leviProduct π` (each `π_i` is stable under right translation)
and stable under right translation by `K_M`. Let `A'_i` be the span of the partial functions in
the `i`-th variable of the elements of `V`. By `exists_partial_finiteDimensional_of_le` it is
finite-dimensional and contained in `(π i).space`. It is stable under right translation by
`K_i`: the partial function of `ψ` at `m`, translated by `k ∈ K_i`, is the partial function at
`m` of the translate of `ψ` by the element of `K_M` equal to `k` in the `i`-th factor and to
`1` elsewhere. Hence every element of `A'_i` is `K_i`-finite (`mem_kFiniteVectors_iff`), so
`A'_i ≤ (π i).KFinite`, and `mem_leviSpan_of_partial` with `leviSpan_mono` gives the claim.
