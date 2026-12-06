# Products of functions and partial evaluations

A linear-algebra lemma about spans of product functions on a finite product of sets. It is
used to show that values of `K`-finite induced functions lie in the tensor product of the
`K`-finite vectors of the blocks (`SliceKFinite`).

## Definition

For a finite index type `ι`, sets `X k` and subspaces `V k ⊆ (X k → ℂ)`,
`productSpan V` is the `ℂ`-span of the functions `m ↦ ∏_k v_k(m_k)` on `∏_k X k` with
`v_k ∈ V k`. It is the image of the algebraic tensor product `⨂_k V k` in the functions on
`∏_k X k`.

## Main results

- `partial_mem_of_mem_productSpan`: for `φ ∈ productSpan V`, a coordinate `i` and a point `m`,
  the partial function `x ↦ φ(m with m_i replaced by x)` lies in `V i`.
- `mem_productSpan_of_partial`: if `φ ∈ productSpan V` and every partial function of `φ` in
  every coordinate `i` lies in a subspace `W i`, then `φ ∈ productSpan W`. No relation between
  `V i` and `W i` is assumed.

## Proof

The first result holds for products, where the partial function is a scalar multiple of `v_i`,
and passes to the span.

For the second, choose for each `i` a complement of `W i` and let `q_i` be the projection onto
`W i` along it. Applying `q_i` in the coordinate `i`, `(T_i φ)(m) = q_i(x ↦ φ(m with m_i = x))(m_i)`,
is linear in `φ`. It fixes `φ`, since all partial functions of `φ` in the coordinate `i` lie in
`W i`, and it sends the product of the `v_k` to the product with `v_i` replaced by `q_i v_i ∈ W i`.
By induction over finite sets `I ⊆ ι`, `φ` lies in the span of products with factors in `W k` for
`k ∈ I` and in `V k` for `k ∉ I`; for `I = ι` this is `productSpan W`.

The argument is elementary and follows no particular source.
