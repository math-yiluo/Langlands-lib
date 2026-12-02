# Proof of Weyl's unitary trick for `𝔰𝔩_n(ℂ)`

This module proves `Langlands.Archimedean.SpecialLinearUnitaryTrickStatement` as the theorem
`Langlands.Archimedean.specialLinearUnitaryTrick`. The statement says that every irreducible
finite-dimensional complex representation `σ` of `𝔰𝔩_n(ℂ)` on `F` has an inner product
`h : InnerProductSpace.Core ℂ F` with `h(σ(X) u, w) + h(u, σ(X) w) = 0` for every
`X ∈ 𝔰𝔩_n(ℂ)` with `Xᴴ = -X`. The auxiliary declarations are in namespace
`Langlands.Archimedean.SpecialLinearUnitaryTrick`.

The proof is algebraic. It does not integrate `σ` to `SU(n)`, the route of the statement's
Markdown page. Instead, `F` becomes a quotient of a subrepresentation of a polynomial
representation that already has an invariant inner product, the Fischer inner product. The
inputs are the following modules:

- `SpecialLinearFischerModel`: the derivations `D_X` (`der`) of `ℂ[x_{jk}]` and the Fischer
  inner product (`fischer`), for which `D_X` is skew-Hermitian when `Xᴴ = -X`
  (`fischer_der_skew`).
- `SpecialLinearLeadingMinors`: the highest weight vectors `w_a = ∏_m Δ_{m+1}^{a_m}`
  (`hwPoly`) built from leading principal minors.
- `SpecialLinearHighestWeight`: the elements `E_ij` (`Eoff`), `E_cc - E_00` (`Ed`) and `H₀`
  (`H0`) of `𝔰𝔩_n(ℂ)`, their brackets, the decomposition `decomp`, and the existence of a
  highest weight vector (`exists_highestWeight`).
- `InvariantInnerProductQuotient`: skew-Hermitian operators pass to quotients
  (`exists_core_of_surjective`).

## Auxiliary declarations

- `Eoff_self`: `Eoff i i = 0`.
- `tau σ`: the representation `X ↦ σ(X) ⊕ D_X` of `𝔰𝔩_n(ℂ)` on `F × ℂ[x_{jk}]` (`tau_apply`).
  It is a Lie algebra homomorphism because `σ` is one and `D_{XY - YX} = [D_X, D_Y]`
  (`der_commutator`).
- `tau_up`, `tau_diag`: if `σ(E_ij) v = 0` for `i < j` and `σ(E_cc - E_00) v = (b_c - b_0) v`,
  then the same holds for `(v, w_a)` under `tau σ`, with `b_c = Σ_{m ≥ c} a_m`. On the
  polynomial side this is `der_single_hwPoly_of_lt` and `der_single_self_hwPoly`.
- `lowerSpan ρ x`: the smallest subspace containing `x` and stable under the lowering
  operators `ρ(E_ij)`, `j < i`. It is defined as an infimum of subspaces. Basic facts:
  `mem_lowerSpan_self`, `lowerSpan_lower` and the minimality `lowerSpan_le`.

The following hold for a representation `ρ` of `𝔰𝔩_n(ℂ)` on any complex vector space `V`, and
a vector `x` with `ρ(E_ij) x = 0` for `i < j` and `ρ(E_cc - E_00) x = κ_c x` for all `c`.

- `apply_of_upper`: an upper triangular `X ∈ 𝔰𝔩_n(ℂ)` acts on `x` by `Σ_c X_cc κ_c`. This
  follows from `decomp`: the terms `X_ij E_ij` with `i < j` kill `x`, those with `j < i`
  vanish, and `Eoff i i = 0`.
- `apply_mem_lowerSpan`: `ρ(X) x ∈ lowerSpan ρ x` for every `X`, again by `decomp`.
- `lowerSpan_stable`: `lowerSpan ρ x` is stable under every `ρ(X)`.
- `lowerSpan_le_sup` (needs only `ρ(H₀) x = μ₀ x`): `lowerSpan ρ x` lies in
  `ℂ x + Σ_{Re c < Re μ₀} V_c`, where `V_c` is the `c`-eigenspace of `ρ(H₀)`.

## Proofs of the auxiliary results

`lowerSpan_stable`: let `N = lowerSpan ρ x` and `N'' = {y ∈ N | ρ(Y) y ∈ N for all Y}`. By
minimality it suffices that `N''` contains `x` and is stable under the lowering operators. The
first is `apply_mem_lowerSpan`. For `y ∈ N''` and `L = E_ij` with `j < i`, we have
`ρ(Y) ρ(L) y = ρ(L) ρ(Y) y + ρ([Y, L]) y` (`map_lie_eq`). Both terms lie in `N`: the first
because `ρ(Y) y ∈ N` and `N` is stable under `ρ(L)`, the second because `y ∈ N''`. So
`ρ(L) y ∈ N''`.

`lowerSpan_le_sup`: since `[H₀, E_ij] = 2(j - i) E_ij` (`lie_H0_Eoff`), `ρ(E_ij)` maps
`V_c` into `V_{c + 2(j - i)}` (`eigen_shift`). For `j < i` this lowers the real part of the
eigenvalue. So the subspace `ℂ x + Σ_{Re c < Re μ₀} V_c` contains `x` and is stable under the
lowering operators: `ρ(E_ij) x` lies in `V_{μ₀ + 2(j - i)}`, and the sum of eigenspaces is
mapped into itself. Minimality gives the inclusion.

## Proof of `specialLinearUnitaryTrick`

Let `σ` be irreducible on `F`, so `F ≠ 0`.

1. **Highest weight vectors.** `exists_highestWeight` gives `v ≠ 0` and `a : Fin n → ℕ` with
   `σ(E_ij) v = 0` for `i < j` and `σ(E_cc - E_00) v = (b_c - b_0) v`. Put `ρ = tau σ` and
   `x = (v, w_a)`. By `tau_up` and `tau_diag`, `x` has the same properties with
   `κ_c = b_c - b_0`. Let `N = lowerSpan ρ x`. It is `ρ`-stable (`lowerSpan_stable`). Since
   `H₀` is diagonal, `ρ(H₀) x = μ₀ x` with `μ₀ = Σ_c (H₀)_cc κ_c` (`apply_of_upper`).
2. **`(u, 0) ∈ N` implies `u = 0`.** The subspace `K = {u | (u, 0) ∈ N}` of `F` is
   `σ`-stable, because `ρ(X)(u, 0) = (σ(X) u, 0)`. By irreducibility `K = 0` or `K = F`.
   Suppose `K = F`. Then `(v, 0) ∈ N`, so by `lowerSpan_le_sup`, `(v, 0) = t x + m` with
   `m ∈ Σ_{Re c < Re μ₀} V_c`. Now `σ(H₀) v = μ₀ v` is the first component of
   `ρ(H₀) x = μ₀ x`, so `(v, 0) - t x = m` is also in `V_{μ₀}`. Eigenspaces for distinct
   eigenvalues are independent (`Module.End.eigenspaces_iSupIndep`), so `m = 0`. Then
   `t w_a = 0` with `w_a ≠ 0` (`hwPoly_ne_zero`), so `t = 0`, and then `v = t v = 0`, a
   contradiction. Hence `K = 0`.
3. **The first projection maps `N` onto `F`.** Its image is `σ`-stable and contains
   `v ≠ 0`, so it is `F` by irreducibility.
4. **`N` is finite-dimensional.** The subspace of pairs whose second component is
   homogeneous of degree `d = Σ_m (m + 1) a_m` contains `x` (`hwPoly_isHomogeneous`) and is
   stable under every `ρ(E_ij)` (`der_isHomogeneous`), so it contains `N`. By step 2, the
   second projection is injective on `N`. It maps `N` into the homogeneous polynomials of
   degree `d`, a finitely generated module (`MvPolynomial.homogeneousSubmodule_fg`).
5. **An invariant inner product on `N`.** Put `c(y, z) = ⟨y₂, z₂⟩`, the Fischer inner
   product of the second components. It is Hermitian, sesquilinear and positive
   semidefinite by the results of `SpecialLinearFischerModel`. It is definite on `N`: if
   `⟨y₂, y₂⟩ = 0`, then `y₂ = 0` (`eq_zero_of_fischer_self`), so `y = (y₁, 0) ∈ N`, and
   `y₁ = 0` by step 2. For `X` with `Xᴴ = -X`, the restriction of `ρ(X)` to `N` is
   skew-Hermitian for `c`, because the second component of `ρ(X) y` is `D_X y₂`
   (`fischer_der_skew`).
6. **Descent to `F`.** Apply `exists_core_of_surjective` to the first projection `N → F`
   (surjective by step 3). The operators `T_X` are the restrictions of `ρ(X)` to `N`, and
   `U_X = σ(X)`, for `X` with `Xᴴ = -X`. The first projection intertwines them because the
   first component of `ρ(X) y` is `σ(X) y₁`. The resulting inner product on `F` is the
   required `h`.

The proof makes no case distinction on `n`.

## Relation to the literature

Steps 1–3 follow the classical proof that an irreducible module is determined by its
highest weight (J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
Graduate Texts in Mathematics 9, Springer, 1972, Theorem 20.3 A, p. 109). There, for maximal
vectors `v⁺ ∈ V` and `w⁺ ∈ W` of the same weight, the submodule of `V ⊕ W` generated by
`(v⁺, w⁺)` maps onto both factors. Here `W` is the polynomial representation, which need not
be irreducible. Instead of the structure theory of standard cyclic modules (Humphreys,
Theorem 20.2, p. 108), the module proves directly that the lowering span is stable
(`lowerSpan_stable`). It shows that `(v, 0)` is not in it by comparing eigenvalues of the
grading element `H₀` (step 2). The irreducibility of `σ` is used in steps 2 and 3.

The polynomial model and the Fischer inner product are described in the Markdown page of
`SpecialLinearFischerModel`, the leading minors in that of `SpecialLinearLeadingMinors`.
