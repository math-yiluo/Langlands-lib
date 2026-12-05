# The dominance order and triangularity for an unramified chart

Module `Langlands.Shimura.Satake.ChartTriangular`, namespace
`Langlands.Shimura.KottwitzUnramified.Satake`.

## The dominance order

`dominanceLe E K p n λ μ` holds when three conditions hold. At every place `w ∣ p` and for
every `j ≤ n`, the sum of the last `j` exponents of `λ_w` is at least that of `μ_w`
(`SatakeAlgebra.suffixSum`). The totals `∑_i λ_w(i)` and `∑_i μ_w(i)` agree. The multiplier
exponents agree.

- `dominanceLe_refl`, `dominanceLe_trans`, `dominanceLe_antisymm`: it is a partial order.
  Antisymmetry uses `suffixSum_succ` (consecutive suffix sums differ by one exponent) and
  `eq_of_suffixSum_eq`.
- `antitone_of_steps` and `antitone_of_mem_dominant`: a dominant cocharacter decreases along the
  positions at every place. `suffixSum_one`: the last suffix sum of length one is the last
  exponent.
- `finite_dominant_le`: only finitely many dominant `λ` satisfy `λ ≤ μ`. Every exponent of
  such a `λ` is at least `μ_w(n-1)`, since `λ_w` decreases and the suffix sum of length one
  gives `λ_w(n-1) ≥ μ_w(n-1)`. It is at most the total of `μ_w` minus `(n-1) μ_w(n-1)`. The
  multiplier exponent is fixed. So the exponents lie in a finite box.

## Triangularity

The valuation bounds concern a chart of positive rank at a place unramified in `K`.

- `val_diag_of_torus_mem_level`: the diagonal entries of a point of `T ∩ K_p` have valuation
  `1`.
- `val_diag_torus`: for a point `t` of the torus, written `t = λ(p) u` with `u ∈ T ∩ K_p`
  (module `Langlands.Shimura.Satake.ChartValuation`), the diagonal entry at `(w, i)` has
  valuation `exp(-λ_w(i))`.
- `val_diag_borel`: the same holds for a point `b` of the Borel subgroup and the cocharacter of
  its torus part.
- `chartValuation_subsets` preserves the place-wise exponent totals and the multiplier
  exponent. For every set of positions at a place, the sum of the corresponding Iwasawa
  exponents is at least the least sum of Cartan exponents over sets of that cardinality.
- `chartValuation_dominanceLe`: for dominant `μ` and `k` in the level, the Iwasawa valuation
  `ν(k μ(p))` (`chartValuation`) satisfies `ν(k μ(p)) ≤ μ`.

For `chartValuation_subsets`, write `b = k μ(p) k₀ ∈ B` with `k₀` in the level, as
in the definition of `ν`. Then `ν(k μ(p)) = λ` is the cocharacter of the torus part of `b`. At
each place the coordinate of `b` is `A · diag(p^{μ_w}) · B'`, with `A` and `B'` the coordinates
of `k` and `k₀`, integral with integral inverses. It is upper triangular with diagonal
valuations `exp(-λ_w(i))`. Enumerate the chosen set in increasing order and apply
`SatakeAlgebra.sum_emb_ge_of_triangular` to its principal minor.
`SatakeAlgebra.sum_eq_of_triangular` gives equal totals (module
`Langlands.Shimura.Satake.TriangularMinors`). For the multiplier exponents, summing
`λ_w(i) + λ_{w̄}(rev i) = λ_c` over `i` gives `n λ_c = ∑ λ_w + ∑ λ_{w̄}`. The same identity holds
for `μ`, and the totals agree, so `λ_c = μ_c` since `n > 0`.

For `chartValuation_dominanceLe`, apply the subset bound to the last `j` positions. When `μ`
is dominant, its last `j` positions attain the least sum. The Iwasawa valuation is right
invariant under the level, so the resulting suffix-sum bound holds throughout the double
coset of `μ(p)`.

## Source

Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979), §4.2 (printed
p. 148), source `cartier-1979-representations-padic-groups`, derives triangularity using
the intersection `K m′ K ∩ N m K`, where `m` and `m′` represent `λ` and `λ′` respectively.
The estimate following (27) places `λ′ − λ` in the cone spanned by the positive roots
when this intersection is nonempty.
