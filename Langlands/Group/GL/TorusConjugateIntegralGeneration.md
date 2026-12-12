# Generators of the integral matrices that stay integral under a torus conjugation

All declarations are in `Langlands.GeneralLinear.TorusConjugateIntegral`. Throughout, `F` is a
field with a valuation `v : Valuation F Γ₀` into a linearly ordered commutative group with zero,
`K = integralSubgroup v.integer m` is the group of invertible `(m+1) × (m+1)` matrices whose
entries and whose inverse's entries lie in the valuation ring `v.integer`, `ϖ : Fˣ`, and
`torus ϖ f = diag(ϖ^{f 0}, …, ϖ^{f m})` is `Iwasawa.torus` for an exponent `f : Fin (m+1) → ℤ`.

## Statement

`conjIntegral v ϖ f` is the subgroup `K ∩ (torus ϖ f) K (torus ϖ f)⁻¹`, that is the `k ∈ K`
with `(torus ϖ f)⁻¹ * k * torus ϖ f ∈ K` (`mem_conjIntegral`). Its `(i, l)` entry condition is
`ϖ^{f l - f i} k i l ∈ v.integer` (`torus_conj_apply`).

`conjIntegral_le` is the generation theorem. Assume `v ϖ ≤ 1` and `f` antitone
(`f 0 ≥ f 1 ≥ … ≥ f m`). A subgroup `S` of `GL_{m+1}(F)` contains `conjIntegral v ϖ f` as soon as
it contains

1. every lower unipotent matrix with entries in `v.integer`,
2. every diagonal matrix `diagonalUnits d` with `v (d i) = 1` for all `i`, and
3. every upper unipotent matrix lying in `conjIntegral v ϖ f`.

All three kinds of generators lie in `conjIntegral v ϖ f`: the first by
`lowerUnipotent_mem_conjIntegral` (this uses `v ϖ ≤ 1` and `f` antitone), the second by
`diagonalUnits_mem_conjIntegral`, the third by hypothesis. So `conjIntegral v ϖ f` is exactly the
subgroup they generate.

## Proof

The proof is Gaussian elimination from the last index to the first.

- `colOp j w = 1 + ∑ᵢ wᵢ E_{i j}` and `rowOp j w = 1 + ∑ₗ wₗ E_{j l}` are the elementary
  matrices. Left multiplication by `colOp j w` adds `wᵢ` times row `j` to row `i`
  (`colOp_mul_apply`). Right multiplication by `rowOp j w` adds `wₗ` times column `j` to column
  `l` (`mul_rowOp_apply`). When `w j = 0` they are invertible (`colOpGL`, `rowOpGL`). They are
  upper or lower unipotent according to the support of `w` (`colOpGL_mem_upperUnipotent`,
  `colOpGL_mem_lowerUnipotent`, `rowOpGL_mem_lowerUnipotent`).
- Integrality: an invertible matrix with integral entries and a unit determinant lies in `K`
  (`mem_integralSubgroup_of_det`, via the adjugate). Hence integral unipotent matrices lie in
  `K`. Every element of `K` has a unit determinant (`valuation_det_eq_one`). Therefore
  membership in `conjIntegral` only needs integral entries of `k` and of its conjugate
  (`mem_conjIntegral_of_entries`). Every column of an element of `K` has an entry of
  valuation `1` (`exists_unit_entry`).
- `Cleared t k` says that the off-diagonal entries of `k` in all rows and columns of index at
  least `t` vanish. Induction on `t` shows that every `k ∈ conjIntegral v ϖ f` with
  `Cleared t k` lies in `S`.
  - For `t = 0`, `k` is diagonal. Since `k⁻¹` is integral too, each diagonal entry is a unit,
    so `k = diagonalUnits d` (`mem_of_cleared_zero`).
  - For the step from `t + 1` to `t`, put `j = t`. Column `j` of `k` is zero below the
    diagonal, so a unit entry `k i j` has `i ≤ j`. If `k j j` is not a unit, adding row `i` to
    row `j` makes it one. That operation is an integral lower unipotent matrix
    (`exists_pivot`). Then the upper unipotent matrix `colOp j w` with `wᵢ = -k i j / k j j`
    (`i < j`) clears column `j` above the pivot. It lies in `conjIntegral v ϖ f` because
    `ϖ^{f j - f i} k i j` is integral. Finally the integral lower unipotent matrix
    `rowOp j w'` with `w'ₗ = -k j l / k j j` (`l < j`) clears row `j` to the left of the pivot
    (`exists_clear`). The product satisfies `Cleared t`, and the three factors lie in both
    `S` and `conjIntegral v ϖ f`.
  - `Cleared (m + 1) k` holds for every `k`, which gives the theorem.

## Use

This kind of generation statement is the group-theoretic input for comparing a splitting of a
covering group on `K` with conjugation by torus elements, as in D. Kazhdan and S. J. Patterson,
*Towards a generalized Shimura correspondence*, Adv. Math. 60 (1986), 161–234, §3
(Proposition 3.2). Each
generator's conjugate is computed separately, and the subgroup on which the two sides agree
contains all of them.
