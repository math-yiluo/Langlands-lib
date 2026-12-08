# Induction in stages for archimedean block induction: membership in the induced space

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, shows that the
induced map `stageMap C z L` of `StageInduction.lean`, with `L = ⊗_i T_i` built from blockwise
maps `T_i` (`StageTensor.tensorMap`), sends `K`-finite functions to `K`-finite functions of the
induced space of a refined shape. `F = ℝ` or `ℂ` (any `RCLike` field) and `K = unitaryCompact F N`
(`O(N)` or `U(N)`).

Notation: `C` is a block shape of `N` with block sizes `n_1, …, n_c` and block Levi
`M_C = ∏_i GL_{n_i}(F)`; `D` is a refinement of `C` (`D i` a block shape of `n_i`) and
`C.flatten D` the flattened shape, whose blocks are numbered by the pairs `(i, j)` through
`C.flattenBlockEquiv D`. For a coarse parameter `z : Fin c → ℂ` and a flattened parameter
`s`, `s|_i - z_i` is the parameter `j ↦ s(i, j) - z_i` of `D i`. The induced space
`inducedSpace π s`, its `K`-finite part `inducedKFinite π s`, the slices `slice B s f g` and the
tensor product `leviProduct π` of block spaces are those of `Archimedean/Basic.lean`.

## Products of elements of spans

- `prod_mem_of_mem_span`: if the products `x ↦ ∏_i g_i(p_i x)` of generators `g_i ∈ G_i` lie in
  a submodule `S`, so do the products of elements `Φ_i` of the spans of the `G_i`. Proof: by
  induction over the set of factors that are only known to lie in the span, using
  `Submodule.span_induction` in one factor at a time.
- `prodSpan_apply_map`: an element `φ` of the span of products of the spaces `W_j`
  (`RealLeviProducts.prodSpan W`) satisfies `φ(τ_j(κ_j))_j = φ(κ)` whenever maps `τ_j` leave
  every element of `W_j` invariant. Proof: by `StageTensor.prodSpan_induction`.

## Blocks of a flattened shape

- `flattenBlocks D ρ`, for blocks `ρ i` of the refinements `D i`, are the blocks of
  `C.flatten D`: the block numbered by `(i, j)` is `ρ i j`.
- `prod_mem_leviProduct_flatten`: for `φ_i ∈ leviProduct (ρ i)`, the function
  `x ↦ ∏_i φ_i(x_i)` on the flattened Levi, with `x_i` the `i`-th component of `x` under
  `Geometric.flattenedLeviProductEquiv`, lies in `leviProduct (flattenBlocks D ρ)`. Proof:
  `prod_mem_of_mem_span` reduces to products of vectors, which are reindexed from the pairs
  `(i, j)` to the flattened blocks (`Fintype.prod_sigma'`, `Fintype.prod_equiv`).
- `flatten_slice_mem_leviProduct`: for `Φ` in the span of products of the block inductions
  `I_{D_i}(ρ_i, s|_i - z_i)` and `h ∈ M_C`, the function
  `x ↦ (∏_i χ_{D_i, s|_i - z_i}(x_i))⁻¹ Φ(x̄ h)` on the flattened Levi lies in
  `leviProduct (flattenBlocks D ρ)`; here `x̄ = coarseLevi D x`. Proof: for a product
  `Φ = ∏_i v_i` this is the product of the slices of the `v_i` at `h_i`, and
  `prod_mem_leviProduct_flatten` applies; the general case follows by
  `StageTensor.prodSpan_induction`.

## Compact equivariance and `K`-finiteness

- `isSliceEquivariant_tensorMap`: if every `T_i` commutes on `Z_i` with right translation by
  `K_i = unitaryCompact F n_i`, and the slices of `f` at points of `K` lie in the span of
  products of the `Z_i`, then `f` satisfies the hypothesis `IsSliceEquivariant C z (⊗_i T_i) f`
  of `StageInduction.lean`. Proof: `StageTensor.tensorMap_comp_map`.
- `stageMap_mem_kFiniteVectors`: under `IsSliceEquivariant C z L f`, if `f` is `K`-finite then
  so is `stageMap C z L f`. Proof: by `stageMap_mul_compact` the right `K`-translates of
  `stageMap C z L f` are the images of the right `K`-translates of `f`, so their span lies in the
  image of a finite-dimensional space.

## Membership

`stageMap_mem_inducedKFinite`. Let `V` be a space of smooth functions on `GL_N(F)`, stable under
right translation by `K` and under all right derivatives, left invariant under the unipotent
radical of `C`, and such that the slices along `C` of its `K`-finite functions at points of `K`
lie in the span of products of spaces `Z_i` of smooth functions on `GL_{n_i}(F)`. Let `T_i` map
`Z_i` into `I_{D_i}(ρ_i, s|_i - z_i)` and commute on `Z_i` with right translation by `K_i` and
with right derivatives. Then for every `K`-finite `f ∈ V`,
`stageMap C z (⊗_i T_i) f ∈ inducedKFinite (flattenBlocks D ρ) s`.

Proof. The `K`-finite functions of `V` are stable under right derivatives
(`rightDerivative_mem_kFiniteVectors`), so every iterated right derivative of `f` is again a
`K`-finite function of `V`, and all of them satisfy `IsSliceEquivariant`
(`isSliceEquivariant_tensorMap`). The slices at points of `K` of each of them lie in a
finite-dimensional subspace of the span of products of the `Z_i`: the image under the slice at
`1` of the span of its right `K`-translates. Hence `rightDerivative_stageMap_tensorMap`
(`StageDerivative.lean`) applies at every stage, and induction over the word of directions gives
`R(X_1) ⋯ R(X_k) stageMap(f) = stageMap(R(X_1) ⋯ R(X_k) f)`. It remains to show that
`stageMap(f')` is covariant for every `K`-finite `f' ∈ V`:

- left invariance under the flattened unipotent radical is `stageMap_unipotent`
  (`StageInduction.lean`); its hypothesis holds because the functions of the block inductions
  are left invariant under the unipotent radicals of the `D_i` (`prodSpan_apply_map`);
- the slice at `g = q κ` (the chosen factorization `iwasawa_eq`) is, by
  `slice_flatten_stageMap`, `χ_{C,z}(m_q)` times the function of `flatten_slice_mem_leviProduct`
  for `Φ = (⊗_i T_i)(slice C z f' κ)`, which lies in the span of products of the block
  inductions (`StageTensor.tensorMap_mem_prodSpan`).

Smoothness is `contMDiff_stageMap` (`StageSmooth.lean`), with the inducing character and the
values of `⊗_i T_i` on the span of products of the `Z_i` smooth on the block Levi
(`isLeviSmooth_inducingCharacter`, `isLeviSmooth_tensorMap`). `K`-finiteness is
`stageMap_mem_kFiniteVectors`.

The module `StageRestriction` supplies the hypothesis on slices for `V` the induced space of a
flattened shape.

This is internal infrastructure for induction in stages, a standard property of parabolic
induction used throughout Moeglin–Waldspurger (1989), Chapter I.
