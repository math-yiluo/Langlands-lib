# Algebraic assembly of the difference operator

This module contains the algebra that turns annihilators of the single terms of the
constant-term formula into the root functions of `IntertwiningConstantTermDifferenceStatement`
(J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §8.5, pp. 224–225). Throughout, `Γ` is a group, `T_t = leftTranslationEnd t`
is the left translation by `t ∈ Γ` on complex functions on `Γ`, and `E` is a type of parameters.

- `exists_fin_enum_of_multiset`: for a multiset `Z` of functions `E → ℂ` there are `k` and
  functions `root j`, `j < k`, all members of `Z`, with
  `∏_j (X - root j λ) = ∏_{ρ ∈ Z} (X - ρ λ)` for every `λ`.
- `exists_fin_enum_of_multiset'`: for a multiset `Z` of labels of a type `α` and a map
  `g : α → E → ℂ` there are `k` and labels `z j ∈ Z`, `j < k`, with
  `∏_j (X - g (z j) λ) = ∏_{a ∈ Z} (X - g a λ)` for every `λ`.
- `aeval_multiset_prod_eq_zero_of_le`: for multisets `Z' ≤ Z` of complex polynomials, if the
  product of `Z'` evaluated at `T_t` annihilates `Ψ`, so does the product of `Z`.
- `differentiable_const_mul_exp_comp`: for a complex vector space `E`, `a ∈ ℂ`, a complex linear
  form `L` on `E` and a linear isomorphism `e : ℂⁿ ≃ E`, the function `s ↦ a exp(L(e s))` is
  differentiable on `ℂⁿ`.
- `exists_roots_of_terms`, the assembly. Let `E` be a complex vector space, `ι` and `I` finite
  types, `f ≠ 0` a complex polynomial, `κ i j ≠ 0` complex numbers, `A i` complex linear forms on
  `E`, `D i j` complex polynomials with `D i j (0) ≠ 0`, `S` a subset of `E`, and `Φ j λ`,
  `Ψ i j λ` complex functions on `Γ`, for `i ∈ I`, `j ∈ ι`, `λ ∈ E`. Assume that
  - `Φ j λ = ∑_i Ψ i j λ` for `λ ∈ S`;
  - for `λ ∈ S`, the product `∏_r (X - κ i j e^{A i λ} r)` over the multiset of roots `r` of
    `D i j`, evaluated at `T_t`, annihilates `Ψ i j λ`;
  - there is `λ₀ ∈ E` such that `A i λ₀` is a nonzero real number for every `i`.

  Then there are `k` and functions `root m : E → ℂ`, `m < k`, each differentiable in every linear
  coordinate system `ℂⁿ ≃ E`, such that `f(root m λ₁) ≠ 0` for all `m` at some `λ₁ ∈ E`, and
  `∏_m (X - root m λ)` evaluated at `T_t` annihilates `Φ j λ` for every `λ ∈ S` and every `j`.

## Proof

The two enumerations list the multiset (`Multiset.toList`) and index the list by `Fin` of its
length. For `aeval_multiset_prod_eq_zero_of_le`, write `Z = Z' + W`; the product of `Z` is the
product of `W` times that of `Z'`, and the factor for `Z'` acts first. For
`differentiable_const_mul_exp_comp`, the linear form `L ∘ e` on `ℂⁿ` is continuous, and the
complex exponential of a differentiable function is differentiable.

For `exists_roots_of_terms`, take as labels the triples `((i, j), r)` with `r` a root of `D i j`,
counted with multiplicity, and to a label attach the function `λ ↦ κ i j e^{A i λ} r`. Let `Z` be
the multiset of all labels, the sum over `i` and `j` of the label multisets `Z i j`, and enumerate
it by `exists_fin_enum_of_multiset'`; the root functions are the attached functions.

- Each root function is `λ ↦ κ i j e^{A i λ}` times a constant, hence differentiable in linear
  coordinates by `differentiable_const_mul_exp_comp`.
- No label has `r = 0`, since `D i j (0) ≠ 0`. So each root function is `a e^{A i λ}` with
  `a = κ i j r ≠ 0`, and `exists_real_smul_eval_exp_ne_zero` (module `Separation`), applied with
  `λ₀`, gives a real `s` with `f(root m (s λ₀)) ≠ 0` for all `m`; take `λ₁ = s λ₀`.
- For `λ ∈ S`, the product over all labels is the product over `Z`, and `Z i j ≤ Z`. By
  hypothesis the product over `Z i j` annihilates `Ψ i j λ`, so the full product does
  (`aeval_multiset_prod_eq_zero_of_le`), and therefore it annihilates the sum `Φ j λ`.
