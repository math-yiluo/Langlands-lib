# Locally finite symmetric operators

Module: `Langlands.Analysis.LocallyFiniteSymmetric`.

Let `E` be a complex inner product space, not necessarily complete, and `T : E →ₗ[ℂ] E` a
linear operator that is

- symmetric: `⟪T x, y⟫ = ⟪x, T y⟫`, and
- locally finite (`IsLocallyFinite T`): every vector lies in a finite-dimensional `T`-stable
  subspace.

The structure `IsDiag T` records both conditions. Such an operator is diagonalizable in the
algebraic sense, with real eigenvalues. The module proves this and the elementary facts about
the eigenspace projections that spectral estimates need. It is linear algebra; no completeness
or continuity is used.

## Definitions

- `IsLocallyFinite T`: every `x` lies in a finite-dimensional submodule `W` with `T W ⊆ W`.
- `eig T μ` for `μ : ℝ`: the eigenspace `Module.End.eigenspace T μ`.
- `IsDiag T`: `T` is symmetric and locally finite.
- `proj h μ` (for `h : IsDiag T`): the projection onto `eig T μ` along the other eigenspaces,
  defined through the internal direct sum decomposition below.

## Main results

- `isLocallyFinite_of_poly`: if every `x` is killed by some nonzero polynomial in `T`, i.e.
  `∑_{i ≤ m} c_i Tⁱ x = 0` with `c_m ≠ 0`, then `T` is locally finite: `x` lies in the
  `T`-stable span of `x, T x, …, T^{m-1} x`.
- `iSup_eig_eq_top`, `isInternal_eig`: `E` is the internal direct sum of the real eigenspaces
  `eig T μ`.
- Projections: `proj_mem`, `apply_proj` (`T (proj h μ x) = μ • proj h μ x`), `proj_apply`,
  `proj_of_mem`, `proj_of_mem_ne`. `exists_finset_sum_proj` and `sum_proj_eq`: every `x` is the
  sum of its components `proj h μ x` over a finite set of eigenvalues.
- `proj_comm`: the projections commute with every linear operator `S` that commutes with `T`.
- `inner_eq_zero_of_mem`: eigenspaces for different eigenvalues are orthogonal.
  `inner_sum_smul_proj` and `norm_sq_and_re_inner` express `‖x‖²` and `re ⟪T x, x⟫` through
  the components: `‖x‖² = ∑ ‖proj h μ x‖²` and `re ⟪T x, x⟫ = ∑ μ ‖proj h μ x‖²`.
- `re_inner_apply_le`: if `x` has no component of eigenvalue `> s`, then
  `re ⟪T x, x⟫ ≤ s ‖x‖²`. `le_re_inner_apply`: if `x` has no component of eigenvalue `< s`,
  then `s ‖x‖² ≤ re ⟪T x, x⟫`.

## Proofs

- Diagonalization. Given `x`, choose a finite-dimensional `T`-stable `W ∋ x`. The restriction
  `S = T|_W` is symmetric on a finite-dimensional inner product space, so Mathlib's
  `LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot` shows that the
  eigenspaces of `S` span `W`. Each eigenvalue of `S` is real
  (`LinearMap.IsSymmetric.conj_eigenvalue_eq_self`), and an eigenvector of `S` is an
  eigenvector of `T` for the same eigenvalue. Hence `x ∈ ⨆ μ : ℝ, eig T μ`. Independence of
  eigenspaces (`Module.End.eigenspaces_iSupIndep`, composed with the injective map `ℝ → ℂ`)
  then gives the internal direct sum (`DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`).
- `proj h μ` is the `μ`-component of the inverse of the bijection
  `⨁ μ, eig T μ → E`. Its properties follow from the uniqueness of the decomposition.
- `proj_comm`: `S` maps each eigenspace into itself, so `S` applied to the decomposition of `x`
  is the decomposition of `S x`.
- Orthogonality: for `u ∈ eig T μ`, `w ∈ eig T ν`, symmetry gives `μ ⟪u, w⟫ = ν ⟪u, w⟫`.
- The quadratic form bounds follow by expanding `x` into its components, using orthogonality,
  and bounding each eigenvalue by `s`.
