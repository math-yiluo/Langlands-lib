# Rescaling and multiplying annihilating translation polynomials

Facts about complex polynomials evaluated at the left translation `T_t = leftTranslationEnd t`
acting on complex functions on a group `Γ`. They are used to put the annihilators of the terms of
the constant-term formula of J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), (6.17), in the
product form `∏ (T_t - root)` required by `IntertwiningConstantTermDifferenceStatement`.

- `aeval_comp_leftTranslationEnd_mul_eq_zero`: let `a, h ∈ ℂ` with `h ≠ 0` and `χ, Ψ : Γ → ℂ`. If
  `χ(tᵏ g) = hᵏ χ(g)` for all `k ∈ ℕ` and `g`, and `D(a⁻¹ X)` evaluated at `T_t` annihilates `Ψ`,
  then `D((a h)⁻¹ X)` evaluated at `T_t` annihilates `g ↦ χ(g) Ψ(g)`.
- `aeval_prod_roots_eq_zero_of_comp`: for a complex polynomial `D ≠ 0` and `b ≠ 0`, if `D(b⁻¹ X)`
  evaluated at `T_t` annihilates `Ψ`, then so does `∏_r (X - b r)`, the product over the multiset
  of roots `r` of `D`.
- `aeval_prod_sum_eq_zero`: for a finite set `s` of indices, polynomials `Dᵢ` and functions `Ψᵢ`,
  if `Dᵢ` evaluated at `T_t` annihilates `Ψᵢ` for every `i ∈ s`, then `∏_{i ∈ s} Dᵢ` annihilates
  `∑_{i ∈ s} Ψᵢ`.

## Proof

For the first, `aeval_comp_leftTranslationEnd_apply` writes both sides at a point `y` as sums over
the coefficients of `D`; the `k`-th term for `χΨ` is
`D_k ((a h)⁻¹)ᵏ χ(tᵏ y) Ψ(tᵏ y) = χ(y) D_k (a⁻¹)ᵏ Ψ(tᵏ y)` by the hypothesis on `χ` and
`h⁻ᵏ hᵏ = 1`, so the sum is `χ(y)` times the vanishing sum for `Ψ`.

For the second, `ℂ` is algebraically closed, so `D = lead(D) ∏_r (X - r)` over its multiset of
roots, whose cardinality is written `n`. Composing with `b⁻¹ X` and using
`b⁻¹ X - r = b⁻¹ (X - b r)` gives `D(b⁻¹ X) = lead(D) b⁻ⁿ ∏_r (X - b r)`. The constant
`lead(D) b⁻ⁿ` is nonzero, so the product annihilates `Ψ`.

For the third, the polynomial endomorphism is distributed over the sum, and
the term with index `i ∈ s` vanishes because `∏_{j ∈ s} Dⱼ = (∏_{j ∈ s, j ≠ i} Dⱼ) Dᵢ`
(`Finset.mul_prod_erase` and commutativity of the polynomial ring), so that the product evaluated
at `T_t` is the composite in which `Dᵢ` acts first on `Ψᵢ` and gives `0`.
