# Irreducible quotients for a family of operators and Schur's lemma

This module holds two facts of finite-dimensional linear algebra used to extract an irreducible
quotient with a character from a finite-dimensional module. They are standard; the module
states them for an arbitrary set `S` of operators, with no group or Lie algebra structure.

## Results

- `Langlands.exists_maximal_invariant_submodule`: a nonzero finite-dimensional vector space `Q`
  over a field, with a set `S` of operators, has a proper `S`-invariant subspace `U` that is
  maximal among proper `S`-invariant subspaces. That is, every `S`-invariant `W ⊇ U` is `U` or
  `Q`, so `S` acts irreducibly on `Q ⧸ U`.
- `Langlands.exists_smul_sub_mem_of_maximal_invariant` (**Schur's lemma modulo `U`**): over `ℂ`,
  with `Q` finite-dimensional and `U` as above, an operator `T₀` that preserves `U` and commutes
  with every member of `S` acts on `Q ⧸ U` by a scalar. That is, there is `c ∈ ℂ` with
  `T₀ q - c q ∈ U` for every `q ∈ Q`.

## Proofs

For the first, the proper invariant subspaces form a nonempty family (it contains `0`, which is
proper since `Q ≠ 0`). A finite-dimensional space is Noetherian, so the family has a maximal
member (`set_has_maximal_iff_noetherian`).

For the second, `Q ⧸ U` is nonzero and finite-dimensional over the algebraically closed field
`ℂ`, so the operator induced by `T₀` has an eigenvalue `c` with eigenvector `q₀ + U`
(`Module.End.exists_eigenvalue`). The subspace `W = {q | T₀ q - c q ∈ U}` contains `U` and is
`S`-invariant, because `T₀ (T q) - c T q = T (T₀ q - c q)` for `T ∈ S`. By maximality `W` is
`U` or `Q`. It is not `U`, since `q₀ ∈ W` and `q₀ ∉ U`. So `W = Q`.
