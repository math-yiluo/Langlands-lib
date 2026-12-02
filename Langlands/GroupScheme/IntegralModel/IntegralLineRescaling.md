# Rescaling vectors of a line to generators of an integral structure

Module `Langlands.GroupScheme.IntegralModel.IntegralLineRescaling`, namespace
`Langlands.GroupScheme.IntegralModel.IntegralLineRescaling`. Elementary commutative algebra used
to rescale field-level pinning vectors to integral generators.

Let `A` be a discrete valuation ring with fraction field `E`, `ϖ ∈ A` irreducible, and `V` an
`E`-vector space with a compatible `A`-module structure, and `Λ ⊆ V` an `A`-submodule.

- `zpow_mem_range_iff`: `ϖ^k` (for `k ∈ ℤ`, computed in `E`) lies in the image of `A` exactly
  when `0 ≤ k`; for `k < 0` it would make `ϖ` a unit.
- `zpow_smul_mem_iff`: if the multiples `c • x ∈ Λ` are exactly those with `c ∈ A`, then for a
  unit `u` and integers `n, m`, the vector `ϖ^{-m} • (u ϖ^n) • x` lies in `Λ` exactly when
  `m ≤ n`.
- `exists_zpow_smul_eq`: under the same hypothesis on `x`, every nonzero multiple `v = d • x` can
  be written so that `ϖ^{-n} • v = u • x` for an integer `n` and a unit `u` of `A`
  (`IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible`); moreover `n` is
  determined by `Λ`: `ϖ^{-m} • v ∈ Λ ↔ m ≤ n` for every `m`.
- `eq_of_forall_le_iff`: two integers with the same lower sets coincide.
- `exists_smul_eq_of_finrank_eq_one`: in a one-dimensional subspace, a nonzero vector is a nonzero
  multiple of any other nonzero vector (`finrank_eq_one_iff_of_nonzero'`).
