# Restricting families of local cover elements to a set of places

Let `D : RestrictedProductCocycleData K A` be a family of local central extensions
\(\widetilde G_i\) of groups \(G_i\) by a commutative group \(A\), split over subgroups
\(K_i\) by the lifted levels \(\widetilde K_i\) (`liftedLevel`). Its restricted families
`D.RestrictedLocalCovers` are the families \(x = (x_i)\) with \(x_i \in \widetilde K_i\) for all
but finitely many \(i\); `coverMap` sends them to the global cover. This module restricts
families to a set of indices. For the adelic cover the indices are the places of a number
field, and the module separates the places in a finite set \(S\) from the places outside it.

## Restriction

For a set \(S\) of indices, `restrictIn S` is the monoid endomorphism of the restricted families
with
\[
(\mathrm{restrictIn}_S\, x)_i = \begin{cases} x_i & i \in S,\\ 1 & i \notin S\end{cases}
\]
(`restrictIn_apply_of_mem`, `restrictIn_apply_of_notMem`). It is a restricted family because
\(1 \in \widetilde K_i\). Writing \(x_S = \mathrm{restrictIn}_S\, x\) and
\(x^S = \mathrm{restrictIn}_{S^c}\, x\):

- `restrictIn_mul_restrictIn_compl`: \(x_S\, x^S = x\);
- `commute_restrictIn_restrictIn_compl`: \(x_S\) and \(y^S\) commute for any two families, since
  at every index one of the two components is \(1\);
- `restrictIn_restrictIn` and `restrictIn_restrictIn_compl`: \((x_S)_S = x_S\) and
  \((x^S)_S = 1\);
- `commute_coverMap_restrictIn_restrictIn_compl` and `coverMap_restrictIn_mul_restrictIn_compl`:
  the same commutation and factorization for the images under the homomorphism `coverMap`.

## Pure tensors

Let \(F_i : \widetilde G_i \to M\) be functions with values in a commutative monoid, and let
\(S\) be finite with \(F_i = 1\) on \(\widetilde K_i\) for \(i \notin S\). Then for every
restricted family \(x\) the function \(i \mapsto F_i(x_i)\) has finite support
(`finite_mulSupport_of_eq_one_off`), so \(P(x) = \prod_i F_i(x_i)\) is a finite product
(`finprod`).

- `finprod_eq_finprod_mem_mul_finprod_mem_compl`: a finitely supported product splits as the
  product over \(S\) times the product over its complement, for any set \(S\).
- `finprod_restrictIn_mul_restrictIn_compl`: for families \(a, b\),
  \(P(a_S\, b^S) = \prod_{i \in S} F_i(a_i) \cdot \prod_{i \notin S} F_i(b_i)\).
- `finprod_restrictIn`: \(P(a_S) = \prod_{i \in S} F_i(a_i)\), because the factors outside
  \(S\) are \(F_i(1) = 1\).
- `exchange_finprod_restrictIn`: for families \(a, a', b\),
  \[
  P(a_S\, b^S)\, P(a'_S) = P(a_S)\, P(a'_S\, b^S).
  \]
  Both sides equal \(\prod_{i \in S} F_i(a_i) \cdot \prod_{i \in S} F_i(a'_i) \cdot
  \prod_{i \notin S} F_i(b_i)\).

The exchange identity holds without the normalization \(F_i(1) = 1\) at the indices in \(S\).
So it applies to a pure tensor \(f(\mathrm{coverMap}\, x) = \prod_i F_i(x_i)\) that is spherical
outside \(S\): moving the components outside \(S\) from one family to another does not change
the product of the two values.
