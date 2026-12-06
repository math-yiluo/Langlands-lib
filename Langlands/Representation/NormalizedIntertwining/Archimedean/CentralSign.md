# The central sign of an irreducible archimedean block

For a block `b` of `GL_n(F)`, `F = ℝ` or `ℂ` (module `Archimedean.Basic`), the element
`-1 ∈ K = O(n)` or `U(n)` is central in `GL_n(F)`. This module shows that on the `K`-finite
vectors of an irreducible block it acts by a scalar `c = ±1`.

## Results

- `Block.gkRep_neg_one_comm`: `gkRep (-1)` commutes with `gkRep k` for every `k ∈ K`, since
  `-1` is central in `K`.
- `Block.gkRep_neg_one_mul_self`: `gkRep (-1)` is an involution, since `(-1)² = 1`.
- `Block.gkRep_neg_one_comm_derivative` and `Block.gkRep_neg_one_comm_gkLie`: `gkRep (-1)`
  commutes with the action `gkLie` of `ℂ ⊗_ℝ 𝔤𝔩_n(F)`. For `1 ⊗ X` this is the identity
  `R(X)(R(-1) v)(g) = R(-1)(R(X) v)(g)`: both sides are the derivative at `1` of
  `h ↦ v(g h (-1)) = v(g (-1) h)`, because `-1` commutes with every `h`. The general case
  follows by linearity, writing `z ⊗ X = z • (1 ⊗ X)`.
- `Block.exists_centralSign`: if `b.IsIrreducibleAdmissible`, there is `c` with `c = 1` or
  `c = -1` and `gkRep (-1) v = c • v` for all `K`-finite `v`.

## Proof of `Block.exists_centralSign`

The kernel `W` of `gkRep (-1) - 1` is stable under `K` and under `gkLie`, by the commutation
lemmas. Irreducibility (the first half of `IsIrreducibleAdmissible`, `IsIrreducibleGKModule`)
gives `W = ⊥` or `W = ⊤`. If `W = ⊤`, then `c = 1`. If `W = ⊥`, then for every `v` the vector
`gkRep (-1) v + v` lies in `W`, since `gkRep (-1)` is an involution, so it is `0` and
`c = -1`. Admissibility is not used.
