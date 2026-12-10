# Factorial growth of words in a skew-adjoint family with a compact part

Module: `Langlands.Analysis.SkewFamilyGrowth`.

Let `E` be a complex inner product space, not necessarily complete, and
`D₀, …, D_{N-1}` linear operators on `E`. Let `A : Fin N → Fin N → Fin N → ℝ` and
`w : Fin N → ℝ`. The hypotheses are bundled in the structure `Hyp D A w`:

- `skew`: each `D_a` is skew-adjoint, `⟪D_a x, y⟫ = -⟪x, D_a y⟫`;
- `comm`: `[D_k, D_a] = ∑_b A_{kba} D_b`;
- `weight`: `w_k ∈ {0, 1}`. The indices with `w_k = 1` form the "compact part";
- `skewA`, `block`: for `w_k = 1` the structure constants are antisymmetric,
  `A_{kba} = -A_{kab}`, and vanish when `w_a ≠ w_b`;
- `kfin`: every vector lies in a finite-dimensional subspace stable under the compact part;
- `cfin`, `ccomm`: the operator `C = ∑_a (1 - 2 w_a) D_a²` (`cOp`) is locally finite and
  commutes with every `D_a`.

In the application, the `D_a` are the operators `π(1 ⊗ Y_a)` for a basis `Y_a` of `𝔤` adapted
to `𝔤 = 𝔨 ⊕ 𝔭`, acting on an admissible `(𝔤, K)`-module with a skew invariant form. The compact
part is the basis of `𝔨`, and `C` is the Casimir operator.

The main result extends the factorial estimate of N. R. Wallach, *Real Reductive Groups I*,
Academic Press, 1988, Lemma 6.A.4.1 (printed pp. 220–221). Wallach assumes that the Casimir
operator `C` of `𝔤` acts by a scalar and bounds the powers `Xⁿ v` of a single `X ∈ 𝔤` (his
bound (4), p. 221). Here `C` is only locally finite and commuting with every `D_a`, and arbitrary
words `D_{a₀} ⋯ D_{a_{n-1}}` are bounded. The proof is a spectral argument with two parts.

- The compact Casimir `Ω` controls the growth of spectral support: if every `Ω`-eigenvalue of
  `x` is `≤ s`, then every `Ω`-eigenvalue of `D_a x` is `≤ (√s + c)²` (`Hyp.step`).
- The commuting Casimir `C` gives the lower spectral bound: since `C` commutes with every `D_a`,
  the `C`-eigenvalues of each word applied to `v` are among the finitely many of `v`, so
  `C ≥ -M` on the whole word orbit of `v`. With `∑_a ‖D_a x‖² = 2 re ⟪Ω x, x⟫ - re ⟪C x, x⟫`
  this bounds each letter by `√(2s + M)` (`Hyp.norm_D_le`).

Details are below.

## Definitions

- `kOp D w = -∑_k w_k D_k²`: the Casimir operator `Ω` of the compact part.
- `cOp D w = ∑_a (1 - 2 w_a) D_a²`: the Casimir operator `C`.
- `bword D a = D_{a₀} ⋯ D_{a_{n-1}}` for `a : Fin n → Fin N` (`bword_zero`, `bword_succ`).
- `growth A w = (∑_{k,b,a} w_k A_{kba}²)^{1/2}`, written `c` below (`growth_nonneg`,
  `growth_sq`).
- `tOp D A k`: the operator `D̃_k z = (D_k z_b + ∑_a A_{kba} z_a)_b` on `Fin N → E`.
- `tilde D A w = -∑_k w_k D̃_k²` (`Ω̃`), and `sumOp D z = ∑_a D_a z_a` (`T`).
- `Hyp.below h s`: the vectors all of whose `Ω`-spectral components have eigenvalue `≤ s`.

## Main results

- `Hyp.isDiag_kOp`, `Hyp.isDiag_cOp`: `Ω` and `C` are symmetric and locally finite, so the
  spectral projections of `Langlands.Analysis.LocallyFiniteSymmetric` apply.
  `Hyp.comm_kOp`: `Ω` commutes with the compact part.
- `Hyp.sum_norm_sq_eq`: `∑_a ‖D_a x‖² = 2 re ⟪Ω x, x⟫ - re ⟪C x, x⟫`.
- `Hyp.norm_D_le`: if `x ∈ below s` and `x` has no `C`-component of eigenvalue `< -M`, then
  `‖D_a x‖ ≤ √(2s + M) ‖x‖`.
- `Hyp.re_sum_inner_tilde_le` (the quadratic estimate for `Ω̃`): if `0 ≤ s` and every
  `z_b ∈ below s`, then `re ∑_b ⟪(Ω̃ z)_b, z_b⟫ ≤ (√s + c)² ∑_b ‖z_b‖²`.
- `Hyp.step` (spectral step): if `0 ≤ s` and `x ∈ below s`, then
  `D_a x ∈ below ((√s + c)²)`.
- `Hyp.bound_aux`: iterating the step, for `v ∈ below s₀` without `C`-components below `-M`,
  `bword D a v ∈ below ((√s₀ + n c)²)` and
  `‖bword D a v‖ ≤ ‖v‖ ∏_{j<n} √(2 (√s₀ + j c)² + M)`.
- `Hyp.exists_bound` (factorial bound): for every `v` there is `C_v` with
  `‖D_{a₀} ⋯ D_{a_{n-1}} v‖ ≤ C_v Rⁿ n!` for all `n` and all words `a`, where
  `R = 2 (√2 c + 1)` depends only on `A` and `w`.

## Proofs

- Elementary identities. Skew-adjointness makes each `D_a²` symmetric (`isSymmetric_sq`), with
  `re ⟪D_a² x, x⟫ = -‖D_a x‖²`. This gives `re ⟪Ω x, x⟫ = ∑ w_a ‖D_a x‖²` (`re_inner_kOp`),
  the formula for `re ⟪C x, x⟫` (`re_inner_cOp`), and `sum_norm_sq_eq`. `Ω` is locally
  finite by `kfin`. `Ω` commutes with each compact `D_k` by the commutation relations and the
  antisymmetry and block conditions on `A`.
- `norm_D_le`. By `sum_norm_sq_eq` and the quadratic-form bounds of
  `LocallyFiniteSymmetric` (`re_inner_apply_le`, `le_re_inner_apply`), applied to `Ω ≤ s` and
  `C ≥ -M`.
- The operator `Ω̃`. A direct computation from the commutation relations gives
  `T D̃_k = D_k T` (`sumOp_tOp`) and hence `T Ω̃ = Ω T` (`sumOp_tilde`). For `w_k = 1`, each
  `D̃_k` is skew-adjoint for `∑_b ⟪z_b, y_b⟫` (`inner_tOp`, using `skewA`). Thus
  `re ∑_b ⟪(Ω̃ z)_b, z_b⟫ = ∑_k w_k ∑_b ‖D_k z_b + ∑_a A_{kba} z_a‖²`
  (`re_sum_inner_tilde`). The Minkowski inequality `sum_norm_add_sq_le` and the bound
  `∑_k w_k ‖D_k z_b‖² ≤ s ‖z_b‖²` for `z_b ∈ below s` give the quadratic estimate. The
  compact part preserves `below s` (`D_mem_below`), since it commutes with the spectral
  projections of `Ω`.
- Spectral step. Let `μ > (√s + c)²`. Choose a finite-dimensional subspace `F₀ ∋ x` stable
  under the compact part (`kfin`). Put `F = F₀ ∩ below s`. Then `F` is finite-dimensional and
  stable under the compact part, so `Fᴺ` is stable under `Ψ = Ω̃ - μ` (`tilde_mem`). If
  `Ψ z = 0` with `z ∈ Fᴺ`, the quadratic estimate gives
  `μ ∑ ‖z_b‖² ≤ (√s + c)² ∑ ‖z_b‖²`, so `z = 0`. Thus `Ψ` is injective on the
  finite-dimensional space `Fᴺ`, hence surjective, and `Pi.single a x = Ψ y` for some `y`.
  Applying `T` gives `D_a x = (Ω - μ)(T y)` (`sumOp_single`, `sumOp_tilde`). The `μ`-component
  of `(Ω - μ)(T y)` is zero.
- `bound_aux` is the induction on `n` combining `step`, `proj_cOp_D` (the `C`-condition is
  preserved because `C` commutes with every `D_a`) and `norm_D_le`.
- `exists_bound`. Take `s₀` and `M` to be the sums of the absolute values of the finitely many
  `Ω`- and `C`-eigenvalues of `v`. Put `α = √2 √s₀ + √M` and `m = ⌈α⌉`. Each factor of
  `bound_aux` satisfies `√(2(√s₀ + j c)² + M) ≤ (√2 c + 1)(m + j + 1)`. Then
  `prod_range_le`, `∏_{j<n} (m + j + 1) ≤ 2^{m+n} n!`, gives the bound with
  `C_v = ‖v‖ 2^m`.
