# Finite tensor expansions on finite products of groups

`BiInvariantPiTensorExpansionStatement` concerns a nonempty finite family of Hausdorff
topological groups `G i` indexed by `Fin n` with `0 < n`, together with subgroups `K i` and
`L i`. A Schwartz–Bruhat function on the product that is left invariant under the product of
the `K i` and right invariant under the product of the `L i` is a finite sum of products
`x ↦ ∏ i, α j i (x i)`, where each `α j i` is a Schwartz–Bruhat function on `G i` that is left
invariant under `K i` and right invariant under `L i`. `biInvariantPiTensorExpansion` proves
the statement.

`finConsHomeomorph` identifies `G 0 × ∏ i, G (i + 1)` with the product by `Fin.cons`.
`cons_mul_cons` and `cons_mem_pi` say that `Fin.cons` is multiplicative and sends product
subgroups into the full product subgroup. `pullback_finConsHomeomorph_mem_biInvariant` deduces
that the pullback of an invariant function along `finConsHomeomorph` is invariant under the
products `K 0 × ∏ i, K (i + 1)` and `L 0 × ∏ i, L (i + 1)`.

The proof is by induction on the number of factors, applying the two-factor expansion
`exists_biInvariant_tensor_expansion` to this pullback. With one factor, the tail is a
one-point space and the tail functions are constants. They are absorbed into the first
factor. With more factors, the induction hypothesis expands each tail function, and the
double sum is reindexed by a finite sigma type.
