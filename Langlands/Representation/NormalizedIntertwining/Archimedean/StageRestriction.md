# Induction in stages for archimedean block induction: slices along a coarser shape

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, shows that a
`K`-finite function of the induced space of a flattened shape `C.flatten D` is, along the coarse
shape `C`, a function induced from the tensor product of the block inductions of the
refinements. Combined with `StageMembership.lean` this gives induction in stages for `K`-finite
functions (`stageMap_flatten_mem_inducedKFinite`). `F = ℝ` or `ℂ` (any `RCLike` field) and
`K = unitaryCompact F N` (`O(N)` or `U(N)`).

Notation as in `StageMembership.md`: `C` is a block shape of `N` with block sizes
`n_1, …, n_c` and block Levi `M_C`, `D` a refinement with flattened shape `C.flatten D`, `π i`
blocks of `D i`, `flattenBlocks D π` the blocks of the flattened shape, `z` a coarse and `s` a
flattened parameter, and `s|_i - z_i` the parameter `j ↦ s(i, j) - z_i` of `D i`. The partial
slice `slicePartial (B := C) z 1 i m h` (module `SliceKFinite`) is the function
`x ↦ slice C z h 1 (m with m_i = x)` on `GL_{n_i}(F)`. The equivalence
`e = Geometric.flattenedLeviProductEquiv F C D` identifies the flattened Levi with
`∏_i M_{D_i}`, and `coarseLevi D x ∈ M_C` has the blocks `ι_{D_i}(e(x)_i)`.

## Tuples, unitary and unipotent Levi elements

- `update_mul_mulSingle`, `update_mul_left`, `update_eq_mul_mulSingle`: replacing the `i`-th
  entry of a tuple in a product of groups by a product `x y` is multiplying by `Pi.mulSingle`
  on the right or on the left. `update_mem_of_mem`, `mulSingle_mem_of_mem`: membership in a
  product of subgroups. `prod_mulSingle_eq`: `∏_j v_j((Pi.mulSingle i x)_j) = v_i(x)` when every
  `v_j` is `1` at `1`.
- `leviEmbedding_mem_unitaryCompact'`: a Levi element with unitary blocks is unitary (from
  `LeviTensor.leviEmbedding_mem_unitaryCompact_of_mem`).
- `leviEmbedding_mem_flatten_unipotent`: a Levi element of `C` whose blocks lie in the
  unipotent radicals of the `D_i` lies in the flattened unipotent radical, and
  `unipotentSubgroup_le_flatten`: the unipotent radical of `C` lies in the flattened one. Both
  use `mem_flatten_unipotentSubgroup_iff` (`StageInduction.lean`).

## The flattened Levi

- `coarseLevi_symm`, `coarseLevi_symm_mulSingle`: the blocks of `coarseLevi D (e⁻¹ L)` are the
  `ι_{D_i}(L_i)`; for `L = Pi.mulSingle i l` this is `Pi.mulSingle i (ι_{D_i} l)`.
- `slice_coarseLevi`: `slice C z h g (coarseLevi D x) = (∏_i χ_{D_i, s|_i - z_i}(e(x)_i)) ·
  slice (C.flatten D) s h g x`, from `inducingCharacter_flatten` (`StageInduction.lean`).
- `comp_symm_mem_prodSpan`: for `ψ ∈ leviProduct (flattenBlocks D π)`, the function
  `L ↦ ψ(e⁻¹ L)` on `∏_i M_{D_i}` lies in the span of products of the spaces
  `leviProduct (π i)`. For a product of vectors `v_q` indexed by the flattened blocks, the
  vectors are reindexed by the pairs `(i, j)` with `Equiv.piCongrLeft'`, and the product splits
  as `∏_i ∏_j` (`Fintype.prod_equiv`, `Fintype.prod_sigma`).
- `mulSingle_mem_leviProduct`: hence `l ↦ ψ(e⁻¹(Pi.mulSingle i l))` lies in `leviProduct (π i)`
  (a partial function at `1`, `StageTensor.partialSpan_of_mem_prodSpan`).
- `prod_mul_mem_prodSpan_top`: multiplying an element of a span of products by a product
  function gives an element of the span of products of arbitrary functions.

## Partial slices of induced functions

- `contMDiff_slicePartial`: partial slices of smooth functions are smooth; up to a constant the
  partial slice is the block restriction `LeviTensor.blockRestriction` of a left translate.
- `blockDirection C i Y`: the image of a direction `Y ∈ 𝔤𝔩_{n_i}(F)` in `𝔤𝔩_N(F)`, the derivative
  at `1` of the block inclusion `LeviTensor.blockInclusionMatrix i` applied to `Y`;
  `hasDerivAt_blockSingle_expCurve`: it is the derivative at `0` of `t ↦ ι(Pi.mulSingle i e^{tY})`.
- `rightDerivative_slicePartial`: for smooth `h`,
  `R(Y)(slicePartial h) = slicePartial (R(Ỹ) h) - c(Y) · slicePartial h`, where `Ỹ` is
  `blockDirection C i Y` and `c(Y)` the right derivative at `1` of the determinant character
  `|det|^{z_i + h_i}` of block `i` (`h_i` the half-sum exponent). Proof: along
  `t ↦ x e^{tY}` the partial slice is `χ_{C,z}(m)⁻¹ · |det e^{tY}|^{-(z_i + h_i)} · h(ι(m) γ(t))`
  with `γ(t) = ι(Pi.mulSingle i e^{tY})`, and the product rule together with
  `LeviTensor.hasDerivAt_mul_curve` computes its derivative at `0`; uniqueness of derivatives
  identifies it with `R(Y)` (`LeviTensor.hasDerivAt_mul_expCurve`).
- `slicePartial_mem_covariant`: partial slices of covariant functions of the flattened shape
  are covariant for `D i` with parameter `s|_i - z_i`. Left invariance under the unipotent
  radical of `D i`: `Pi.mulSingle i u` embeds into the flattened unipotent radical and has
  trivial character. Slices: with `x = e⁻¹(Pi.mulSingle i l)`, the slice at `g` of the partial
  slice is `χ_{C,z}(m with m_i = g)⁻¹` times `l ↦ ψ(x)` for the flattened slice `ψ` of `h` at
  `ι(m with m_i = g)`, because `χ_{flat}(x) = χ_{C,z}(Pi.mulSingle i ι(l)) · χ_{D_i}(l)`; then
  `mulSingle_mem_leviProduct` applies.
- `slicePartial_mem_inducedSpace`: partial slices of functions of the induced space of the
  flattened shape lie in `inducedSpace (π i) (s|_i - z_i)`. By `rightDerivative_slicePartial`
  every iterated right derivative of the partial slice of `h` is the partial slice of a function
  of the induced space of the flattened shape, which is covariant.

## Finiteness of partial slices

- `exists_finiteDimensional_partialSpan`: the partial functions in one variable of all elements
  of a finite-dimensional space of sums of products lie in one finite-dimensional space (the
  sum of the partial spans of a finite spanning set, `StageTensor.partialSpan_of_mem_prodSpan`).
- `exists_finiteDimensional_bilinear`: the values of a bilinear map on finite-dimensional
  spaces lie in the range of the induced map on the tensor product.
- `exists_finiteDimensional_partials`: for a linear map `Λ` from a finite-dimensional space `W`
  to sums of products on `∏_j α_j`, operators `ρ_x` of `W` and points `ℓ(x) ∈ α_i`, the
  functions `x ↦ Λ(ρ_x w)(L with L_i = ℓ(x))` for all `w` and `L` lie in one finite-dimensional
  space. Proof: with `Y` the range of `Λ` and `Y_i` the space of its partial functions in the
  variable `i`, the function is `Γ(P_L, w)` for the bilinear map
  `Γ(Q, w)(x) = Q(Λ(ρ_x w))(ℓ(x))` on `Hom(Y, Y_i) × W` and `P_L(y) = y(L with L_i = ·)`.
- `refinedCompactPart D M` and `refinedLeviPart D M`: for `M ∈ M_C`, the unitary factors and the
  Levi components (in `M_{D_j}`) of the parabolic factors of the chosen factorizations
  `M_j = p_j k_j` (`iwasawaParabolic (D j)`, `iwasawaCompact (D j)`); `refinedCompactPart_mem`,
  and `refinedCompactPart_update`, `refinedLeviPart_update` (`Function.apply_update`).
- `slice_one_eq_refined`: for `h` left invariant under the flattened unipotent radical,
  `slice C z h 1 M` is the slice at `1`, at `coarseLevi D (e⁻¹(refinedLeviPart D M))`, of the
  right translate of `h` by `ι(refinedCompactPart D M)`. Proof: `M = U · M' · k` with the
  blockwise unipotent parts `U` (`BlockShape.decomposition`), the character is trivial on `U`
  and `k`, and `ι(U)` lies in the flattened unipotent radical.
- `exists_finiteDimensional_slicePartials`: for a finite-dimensional space `W` of functions of
  the induced space of the flattened shape, stable under right translation by `K`, the partial
  slices in the block `i` of all functions of `W` at all `m ∈ M_C` lie in one finite-dimensional
  space. Proof: by `slice_one_eq_refined` at `m with m_i = x`, the partial slice of `w` is
  `x ↦ Λ(ρ_x w_m)(L with L_i = ℓ(x))`, where `Λ(w)(L) = slice C z w 1 (coarseLevi D (e⁻¹ L))` is
  a sum of products (`slice_coarseLevi`, `comp_symm_mem_prodSpan`,
  `prod_mul_mem_prodSpan_top`), `ρ_x` is right translation by `ι(Pi.mulSingle i k_x)` for the
  unitary factor `k_x` of `x`, `ℓ(x)` is the Levi component of the parabolic factor of `x`, and
  `w_m ∈ W` is a right translate of `w` by `ι` of the unitary factors of `m` off the block `i`;
  then `exists_finiteDimensional_partials` applies.

## Slices of `K`-finite functions and induction in stages

- `slice_mem_prodSpan_of_flatten`: for `f ∈ inducedKFinite (flattenBlocks D π) s` and `κ ∈ K`,
  `slice C z f κ` lies in the span of products of the spaces
  `inducedKFinite (π i) (s|_i - z_i)`. Proof: `slice C z f κ` is the slice at `1` of the right
  translate of `f` by `κ` (`slice_mul_right`), again `K`-finite. With `W` the span of the right
  `K`-translates of `f`, the partial slices of `f` lie in finite-dimensional spaces `A_i`
  (`exists_finiteDimensional_slicePartials`), so the slice lies in the span of products of the
  `A_i` (`RealLeviProducts.mem_prodSpan`). Each partial slice of `f` lies in
  `inducedSpace (π i) (s|_i - z_i)` (`slicePartial_mem_inducedSpace`) and is `K_i`-finite: its
  right translate by `u ∈ K_i` is the partial slice of the right translate of `f` by
  `ι(Pi.mulSingle i u)`, which lies in `A_i`. Then `StageTensor.mem_prodSpan_inf` gives the
  claim.
- `stageMap_flatten_mem_inducedKFinite` (**induction in stages for `K`-finite functions**): let
  `T_i` send the `K`-finite functions of `I_{D_i}(π_i, s|_i - z_i)` into
  `I_{D'_i}(ρ_i, s'|_i - z_i)` and commute there with right translation by `K_i` and with right
  derivatives. Then `stageMap C z (⊗_i T_i)` sends `inducedKFinite (flattenBlocks D π) s` into
  `inducedKFinite (flattenBlocks D' ρ) s'`. This is `stageMap_mem_inducedKFinite`
  (`StageMembership.lean`) for `V` the induced space of the flattened shape, whose hypotheses
  are `rightTranslation_mem_inducedSpace`, `rightDerivative_mem_inducedSpace`,
  `unipotentSubgroup_le_flatten` and `slice_mem_prodSpan_of_flatten`.

Induction in stages is a standard property of parabolic induction, used throughout
Moeglin–Waldspurger (1989), Chapter I; this file proves the form needed for `K`-finite
functions of the archimedean block induction of `Archimedean/Basic.lean`.
