# Annihilating translation polynomials from finite-dimensional spans

Let `Γ` be a group, `ψ : Γ → ℂ` and `T_x = leftTranslationEnd x` the left translation
`(T_x ψ)(g) = ψ(x g)`.

- `exists_aeval_leftTranslationEnd_eq_zero_of_finiteDimensional`: let `S` be a subgroup of `Γ`. If
  the complex span of the translates `g ↦ ψ(x g)`, `x ∈ S`, is finite dimensional, then for each
  `x ∈ S` there is a polynomial `D ≠ 0` with `D(T_x) ψ = 0`.
- `exists_aeval_leftTranslationEnd_eq_zero_eval_zero_ne_zero`: for `x ∈ Γ`, if `D ≠ 0` and
  `D(T_x) ψ = 0`, then there is `D' ≠ 0` with `D'(0) ≠ 0` and `D'(T_x) ψ = 0`.
- `exists_aeval_eq_zero_eval_zero_ne_zero_of_finiteDimensional`: under the hypothesis of the first
  statement, for each `x ∈ S` there is `D ≠ 0` with `D(0) ≠ 0` and `D(T_x) ψ = 0`.

In J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), §8.5, p. 224, exponents `μ_{P'}` are chosen with
`C_{P,P'}φ ∈ 𝒜_{P'}(μ_{P'})` for every `P' ⊂ P`, and the polynomials `f` and `g(λ, ·)` of p. 225
have the roots `a^{w((μ_P)_i)}` and `a^{w'((μ_{P_{w'}})_i + λ) - wλ}` formed from these exponents.
The proof of the difference identity in this directory does not use the spaces
`𝒜_{P'}(μ_{P'})`. Its input is the finite dimensionality of a span of translates
(`ConstantTermSplitComponentFinitenessStatement`), and the polynomials of this module, obtained
from that finite dimensionality, are used in place of the polynomials whose roots are formed
from the exponents.

## Proof

For the first statement let `d` be the dimension of the span. The powers `xᵏ` belong to `S`, so the
`d + 1` translates of `ψ` by `1, x, …, x^d` lie in the span and are linearly dependent. A
nontrivial relation `∑_k c_k ψ(xᵏ ·) = 0` gives the polynomial `D = ∑_k c_k Xᵏ`, which is nonzero
because some `c_k` is, and `D(T_x) ψ = 0` by `leftTranslationEnd_pow_apply`.

For the second, write `D = Xᵐ D'` with `m` the multiplicity of the root `0`, so that `X ∤ D'`
(`exists_eq_pow_rootMultiplicity_mul_and_not_dvd`); then `D' ≠ 0` and `D'(0) ≠ 0`. Since
`T_xᵐ (D'(T_x) ψ) = D(T_x) ψ = 0` and `T_xᵐ` is injective, as `x` is invertible in `Γ`,
`D'(T_x) ψ = 0`.

The third applies the second to the polynomial given by the first.
