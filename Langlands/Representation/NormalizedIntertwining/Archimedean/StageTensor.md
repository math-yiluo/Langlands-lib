# Tensor products of linear maps on spans of product functions

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.StageTensor`, is
linear algebra for induction in stages: it builds the tensor product `⊗_j T_j` of linear maps
`T_j` acting on functions of one variable as a single linear map on functions of several
variables, and proves the identities used when such a map is applied to the restriction of an
induced function to a product of compact factors.

Throughout, `α : Fin c → Type` is a family of sets and each `T_j` is a `ℂ`-linear map on the
space `α_j → ℂ` of all complex functions on `α_j`. The span of product functions is the
Library's `Langlands.Archimedean.RealLeviProducts.prodSpan W`: for subspaces `W_j` of
`α_j → ℂ` it is the span of the functions `κ ↦ ∏_j v_j(κ_j)` on `∏_j α_j` with `v_j ∈ W_j`.
It is the image of the algebraic tensor product `⊗_j W_j` under
`⊗_j v_j ↦ (κ ↦ ∏_j v_j(κ_j))`; this identification is mathematical context and is not
formalized here.

## The map `tensorMap T`

- `partialApply j T` applies `T` to a function of `κ ∈ ∏_i α_i` in the variable `j`, the other
  variables fixed: `(partialApply j T φ)(κ) = T(x ↦ φ(κ with κ_j replaced by x))(κ_j)`. It is
  linear in `φ`. On a product function it replaces the factor `v_j` by `T v_j`
  (`partialApply_prod`).
- `listMap T l` composes the maps `partialApply j (T j)` for the indices `j` of a list `l`;
  for a list without repetitions it replaces the factors `v_j` with `j ∈ l` by `T_j v_j`
  (`listMap_prod`).
- `tensorMap T = listMap T (List.finRange c)` applies `T_j` in every variable. It is defined
  on all functions on `∏_j α_j`, and on product functions
  `tensorMap T (κ ↦ ∏_j v_j(κ_j)) = κ ↦ ∏_j (T_j v_j)(κ_j)` (`tensorMap_prod`). On
  `prodSpan W` it is therefore the tensor product `⊗_j T_j`.

## Identities on spans of product functions

`prod_mem_prodSpan` puts a product of elements of the `W_j` in `prodSpan W`, `prodSpan_mono`
states monotonicity in `W`, and `prodSpan_induction` is the induction principle for membership
in `prodSpan W` (products, zero, sums, scalar multiples). With it, for `φ ∈ prodSpan W`:

- `tensorMap_congr`: `tensorMap T φ = tensorMap T' φ` when `T_j` and `T'_j` agree on `W_j`;
  so only the restrictions `T_j|_{W_j}` matter.
- `tensorMap_mem_prodSpan`: `tensorMap T φ ∈ prodSpan Z` when each `T_j` maps `W_j` into
  `Z_j`.
- `tensorMap_comp`: `tensorMap T (tensorMap S φ) = tensorMap (j ↦ T_j ∘ S_j) φ`.
- `tensorMap_comp_map`: for maps `τ_j : α_j → α_j` with `T_j (v ∘ τ_j) = (T_j v) ∘ τ_j` for
  `v ∈ W_j`, `tensorMap T` commutes with precomposition by `κ ↦ (τ_j(κ_j))_j`. Taking for
  `τ_j` the right translation by an element of a compact group, this is the equivariance of
  `⊗_j T_j` under the product group when each `T_j` is equivariant.
- `comp_mem_prodSpan`: `prodSpan W` is stable under the same precomposition when each `W_j`
  is stable under `v ↦ v ∘ τ_j`.

## Refining the factors

`partialSpan φ j` is the span of the partial functions `x ↦ φ(κ with κ_j replaced by x)` of
`φ` in the variable `j`, over all `κ`. For `φ ∈ prodSpan W`, `partialSpan_of_mem_prodSpan`
gives a finite-dimensional subspace of `W_j` containing `partialSpan φ j`, by induction over
`prodSpan W`: for a product function the partial functions are multiples of `v_j`.

`mem_prodSpan_inf`: if `φ ∈ prodSpan W` and all partial functions of `φ` in each variable `j`
lie in a subspace `Y_j`, then `φ ∈ prodSpan (j ↦ W_j ⊓ Y_j)`. The proof applies the Library's
`Langlands.Archimedean.RealLeviProducts.mem_prodSpan` to the finite-dimensional spaces
`partialSpan φ j`, which lie in `W_j ⊓ Y_j`. In induction in stages this shows that an
element of `prodSpan W` whose partial functions are finite under a compact group lies in the
span of products of finite vectors.
