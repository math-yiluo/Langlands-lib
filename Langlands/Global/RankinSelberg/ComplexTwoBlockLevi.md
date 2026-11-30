# The Levi Jacquet functional of a compact profile of `U(N)`

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockLevi`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockLevi`. It states no `Prop`-valued statement.

Let `φ` be a compact profile of `U(N)`, `N = r + t + 2`, of angular weights `join l₁ l₂`, and let
`translates φ` be the span of its right translates (finite-dimensional, contained in the compact
profiles: `finiteDimensional_translates`, `translates_le_profiles`).

## Restrictions to the blocks

`restrictFirst y F = (x ↦ F(diag(x, y)))` and `restrictSecond x F = (y ↦ F(diag(x, y)))`
(`diag` is `diagU`). They send compact profiles of weights `join l₁ l₂` to compact profiles of
weights `l₁`, respectively `l₂` (`isCompactProfile_restrictFirst`, `isCompactProfile_restrictSecond`):
continuity uses `continuous_diagU_of`; the translates of a restriction are restrictions of
translates by `diag(k, 1)` or `diag(1, k)`; the torus covariance uses `phaseMatrix_join`.

`secondSlices φ` is the image of `translates φ` under `restrictSecond 1`; it contains
`restrictSecond x F` for every `F ∈ translates φ` (`restrictSecond_mem_secondSlices`), since
`diag(x, y) = diag(1, y) diag(x, 1)`. A reproducing system `nodes`, `kernel` for it
(`ComplexTwoBlockFiniteSpans.exists_reproducing`) gives the finite decomposition
`F(diag(x, y)) = ∑_{y' ∈ nodes} F(diag(x, y')) · kernel y' y` (`decomposition`).

## The functional

`leviFunctional μ a hφ q₁ q₂ : translates φ →ₗ[ℂ] (Levi → ℂ)` is
`Λ_q[F](m) = ∑_{y'} W₁[F(diag(·, y'))](q₁)(m₁) · W₂[kernel y'](q₂)(m₂)`, where `W₁`, `W₂` are the
canonical Jacquet families `canonicalJacquetFamily μ (-a)` of the blocks.

- `leviFunctional_eq` (**independence of the decomposition**): for every finite decomposition
  `F(diag(x, y)) = ∑ α_i(x) β_i(y)` by compact profiles, `Λ_q[F](m) = ∑ W₁[α_i](q₁)(m₁) W₂[β_i](q₂)(m₂)`
  (`ComplexTwoBlockFiniteSpans.sum_map_mul_eq` with the evaluation functionals of `profileFamily`).
- `leviFunctional_translate`: `Λ_q[F(· diag(x₀, y₀))](m) = Λ_q[F](m₁ x₀, m₂ y₀)`.
- `leviFunctional_mem`: `Λ_q[F]` lies in the product span `leviProductSpan` of the exact Whittaker
  models `complexWhittakerModel r (characterList l₁ q₁) a` and
  `complexWhittakerModel t (characterList l₂ q₂) a`.
- `differentiable_leviFunctional`: holomorphic along holomorphic families of exponents.
- `leviFunctional_chamber`: if `q₁`, `q₂` lie in the chambers of the blocks and
  `F(diag(x, y)) = ∑_{i ∈ s} α_i(x) β_i(y)` is a finite decomposition by compact profiles, then
  `Λ_q[F](m) = ∑_{i ∈ s} I₁[α_i](m₁) · I₂[β_i](m₂)`, a finite sum of products of the open-cell
  Jacquet integrals `I_j[α] = openCellIntegral (-a) (entryHaar μ ·) (standardSection q_j α)` of the
  blocks.
- `exists_leviFunctional_bound`: for compact sets of exponents there are `C` and `M : ℕ` with
  `‖Λ_q[F](m)‖ ≤ C (max(1, ht(m₁)) max(1, ht(m₂)))^M` for all such `q` and all `m`, where
  `ht = complexMatrixHeight` is Jacquet's matrix height `∑ |g_ij|² + |(g⁻¹)_ij|²`.

This realizes the tensor product of the Jacquet functionals of the two blocks on the restriction
of the induced vector to the Levi (Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981),
p. 333 and Proposition 3.2); the construction through a reproducing system is internal.
