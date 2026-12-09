# Linearly independent families adapted to a flag

Let `k` be a division ring with `q` elements and `V` a finite `k`-module. The number of linearly
independent families of `r` vectors in `V` is `∏_{i < r} (|V| - q^i)` (Mathlib's
`card_linearIndependent`): the `i`-th vector may be any vector outside the span of the previous
ones. This module proves the version in which the `i`-th vector is confined to a subspace `W i`
of an increasing sequence: the count becomes `∏_{i < r} (|W i| - q^i)`. For the coordinate flag
of `k^m` over a finite field this counts invertible matrices with a prescribed block-triangular
pattern of zeros, as needed for the indices of parahoric subgroups in `GL_m` over a local
division algebra (the reductions of these subgroups are such matrix groups over the residue
field).

## Statements

All declarations are in the namespace `Langlands.Combinatorics`.

- `natCard_flag_linearIndependent W hW r`: for a monotone sequence `W : ℕ → Submodule k V`,
  the number of `s : Fin r → V` that are linearly independent with `s i ∈ W i` for every `i` is
  `∏_{i < r} (Nat.card (W i) - q^i)`, where `q = Nat.card k` and the subtraction is that of
  natural numbers.
- `columnSupport k m n`: for a field `k`, the subspace of `k^m = Fin m → k` of vectors whose
  coordinates of index `≥ n` vanish; `mem_columnSupport` unfolds membership and
  `columnSupport_mono` states that it increases with `n`.
- `natCard_columnSupport`: for a finite field `k` and `n ≤ m`, `columnSupport k m n` has `q^n`
  elements.
- `natCard_isUnit_matrix_of_column_support h hh hm`: for a finite field `k` with `q` elements
  and a monotone `h : ℕ → ℕ` with `h b ≤ m` for all `b < m`, the number of invertible
  `M ∈ M_m(k)` with `M a b = 0` whenever `h b ≤ a` is `∏_{b < m} (q^{h b} - q^b)`.

## Proofs

`natCard_flag_linearIndependent` is proved by induction on `r`. A family of length `r + 1` is
split as its first `r` vectors and its last vector; by `linearIndependent_finSnoc` this is an
equivalence between the admissible families of length `r + 1` and the pairs consisting of an
admissible family `s` of length `r` and a vector of `W r` outside `span(s)`. Since `W` is
monotone, `span(s) ⊆ W r`, and `span(s)` has `q^r` elements (`Module.natCard_eq_pow_finrank`
with `finrank_span_eq_card`), so each fibre has `|W r| - q^r` elements (`Set.ncard_sdiff`).
The cardinality of the sigma type is then `|admissible families of length r| · (|W r| - q^r)`,
and the induction hypothesis with `Fin.prod_univ_castSucc` gives the product.

`natCard_columnSupport` restricts a vector of `columnSupport k m n` to the coordinates
`a < n`, an equivalence with the functions on `{a : Fin m // a < n}`, a set of `min m n = n`
elements (`Fin.card_filter_val_lt`).

`natCard_isUnit_matrix_of_column_support` transposes: the columns of `M` form a linearly
independent family exactly when `M` is invertible (`Matrix.linearIndependent_col_iff_isUnit`),
and the vanishing condition says that column `b` lies in `columnSupport k m (h b)`. The flag
count for `W = columnSupport k m ∘ h` and `natCard_columnSupport` give the product.
