# Orthogonality and growth of the Schur functions on the compact torus

Module `Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurAnalysis`.

This module states, without proving them, two analytic properties of the Schur functions
`torusSchurValue ι n λ` on the angle coordinates `θ : ι × Fin n → ℝ` of the diagonal torus of
`∏_{i ∈ ι} U(n)` (module `Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompleteness`):
Weyl's orthogonality relations and polynomial bounds in the weights for all derivatives.

## Notation

`s_λ(θ) = torusSchurValue ι n λ θ` is, for a family `λ = (λ_i)` of non-increasing
`λ_i : Fin n → ℤ`, the product over `i` of `(∏_a z_{i,a})^{m_i} s_{λ_i - m_i}(z_i)` with
`z_{i,a} = exp(i θ_{i,a})`, `m_i` the last entry of `λ_i` and `s` the Jacobi–Trudi determinant.
`V(θ) = vandermonde ι n θ = ∏_i ∏_{a<b} (z_{i,a} - z_{i,b})` (module
`Langlands.Representation.RealReductive.UnitaryCartan`). The box is
`unitaryAngleBox ι n = [0, 2π)^{ι × Fin n}` with Lebesgue measure.

## Statements

- `TorusSchurOrthogonalityStatement ι n`: for families `λ`, `μ` of non-increasing integral
  weights,

  `∫_box |V(θ)|² s_λ(θ) conj(s_μ(θ)) dθ = (n!)^{|ι|} (2π)^{|ι| n}` if `λ = μ`, and `0` otherwise.

- `TorusSchurDerivativeBoundStatement ι n`: for every `k ∈ ℕ` there are `C ∈ ℝ` and `d ∈ ℕ` such
  that for every family `λ` of non-increasing integral weights and every `θ`,

  `‖D^k s_λ(θ)‖ ≤ C (1 + ∑_{i,a} |λ_{i,a}|)^d`,

  where `D^k` is the `k`-th Fréchet derivative (`iteratedFDeriv ℝ k`).

## Mathematical origin

The following outline explains why the statements hold; this module does not prove them.

Orthogonality. By the bialternant formula (Macdonald, *Symmetric Functions and Hall Polynomials*,
2nd ed., I.(3.1)), the factor `i` of `V · s_λ` is
`V_i(z) (∏_a z_a)^{m_i} s_{λ_i - m_i}(z) = ± det(z_a^{λ_{i,b} + n - 1 - b})_{a,b}` with a sign
depending only on `n` (multiplying row `a` of such a determinant by `z_a`, for every `a`, adds one
to every exponent; the Library proves the polynomial identity
`jacobiTrudi_mul_baseAlternant` in `Langlands.Representation.RankinSelberg.SymmetricAlternantBridge`),
so `|V|² s_λ conj(s_μ)` is the product over `i` of `A_{α_i} conj(A_{β_i})`, with
`α_i = λ_i + δ`, `β_i = μ_i + δ` strictly decreasing and `A_α(z) = ∑_σ sgn(σ) ∏_a z_a^{α_{σ a}}`.
Integrating the monomials over `[0, 2π)^n`, only the pairs of terms with equal exponents survive;
for strictly decreasing `α`, `β` these exist only when `α = β`, and then there are `n!` of them,
each contributing `(2π)^n`. This is Weyl's orthogonality of the irreducible characters of `U(n)`
written through the Weyl integration formula (Weyl; see e.g. Bump, *Lie Groups*).

Growth. By the Jacobi–Trudi formula, `s_{λ_i - m_i}` is a determinant of complete homogeneous
polynomials `h_k` with `k ≤ ∑_a |λ_{i,a}| + 2n`, and `h_k(z)` is a sum of at most
`binom(k + n - 1, n - 1)` monomials. Hence `s_λ(θ)` is a trigonometric polynomial
`∑_ν c_ν exp(i ⟨ν, θ⟩)` whose frequencies satisfy `|ν_{i,a}| ≤ C_0 (1 + ∑ |λ|)` and whose
coefficients have `ℓ¹` norm at most a polynomial in `1 + ∑ |λ|`. Each derivative of
`exp(i ⟨ν, θ⟩)` of order `k` has norm at most `‖ν‖^k`.
