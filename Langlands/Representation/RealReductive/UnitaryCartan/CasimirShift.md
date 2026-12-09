# Characters of `∏_i GL_n(ℂ)` on `∏_i U(p_i, n - p_i)` and the Casimir shift

Module `Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift`.

This module defines, on the group `G = productUnitaryGroup ι n p`, the restrictions of the
irreducible holomorphic characters of `∏_i GL_n(ℂ)` and the eigenvalues of the Casimir operator on
them, and states, without proving it, the property of the Casimir operator that turns the
smoothness of a test function into the rapid decay of its character coefficients.

## Setting

`G` is the unitary subgroup `{g | g σ_p(g) = 1}` of the units of `ι → M_n(ℂ)` for the signature
adjoint `σ_p` (module `Langlands.Representation.RealReductive.UnitaryCartan`); its factor `i` is the
unitary group `U(r_i, n - r_i)` of the hermitian form `J_i = diag(1^{r_i}, (-1)^{n - r_i})`,
`r_i = min(p_i, n)` (no bound on `p` is imposed; a factor with `p_i ≥ n` is the compact group
`U(n)`; the title writes this group as `U(p_i, n - p_i)`). For `g ∈ G` write `g_i = unitaryMatrices ι n p g i` for its factors and
`χ(g) : ι → Fin n → ℂ` for the family of the coefficients of `X^k`, `k < n`, of the characteristic
polynomials of the `g_i`. A test function is a function `f : G → ℂ` with
`IsTestFunction ι n p f`: compact support and the restriction of a smooth function on
`ι → M_n(ℂ)`.

## Definitions

- `unitaryCompleteSymm ι n p g i k : ℂ` for `k : ℤ`. For `k ≥ 0` it is the coefficient of `t^k` of
  the formal power series `det(1 - t g_i)⁻¹`, where `det(1 - t g_i)` is computed as the reverse
  `Polynomial.reverse` of the characteristic polynomial of `g_i` (it has constant coefficient `1`,
  so it is invertible in `ℂ⟦t⟧`); for `k < 0` it is `0`. If `z_1, …, z_n` are the eigenvalues of
  `g_i`, then `det(1 - t g_i) = ∏_a (1 - z_a t)` and this is the complete homogeneous symmetric
  polynomial `h_k(z_1, …, z_n)` (Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.,
  I.2, (2.5)).
- `lastWeight μ : ℤ` for `μ : Fin n → ℤ`: the entry `μ_{n-1}`, and `0` if `n = 0`. For a
  non-increasing `μ` it is the smallest entry, and `μ - lastWeight μ` is a partition with at most
  `n` parts.
- `unitaryCharacter ι n p λ g : ℂ` for `λ : ι → Fin n → ℤ`:

  `χ_λ(g) = ∏_i det(g_i)^{m_i} · det (h_{λ_{i,a} - m_i - a + b}(g_i))_{0 ≤ a, b < n}`,
  `m_i = lastWeight (λ i)`,

  with `h_k = unitaryCompleteSymm ι n p g i k` and the integer power `det(g_i)^{m_i}` (the
  determinant is invertible on `G`). For non-increasing `λ_i`, the determinant is the Jacobi–Trudi
  expression of the Schur polynomial `s_{λ_i - m_i}` of the eigenvalues of `g_i` (Macdonald, I.3,
  (3.4)), so the `i`-th factor is the character of the irreducible holomorphic representation of
  `GL_n(ℂ)` with highest weight `λ_i` (Weyl's character formula), evaluated at `g_i`. These two
  identifications explain the definition; this module does not prove them.
- `unitaryCasimirEigenvalue λ : ℝ`:

  `c(λ) = ∑_i ∑_{a < n} λ_{i,a} (λ_{i,a} + n - 1 - 2a)`.

  For each `i` this is `|λ_i + ρ|² - |ρ|²` with `ρ_a = (n - 1)/2 - a`, the scalar by which the
  Casimir element `∑_{a,b} E_{ab} E_{ba}` of the trace form of `gl_n(ℂ)` acts on the irreducible
  representation of highest weight `λ_i` (Knapp, *Lie Groups Beyond an Introduction*, 2nd ed.,
  Proposition 5.28): on a highest weight vector it equals
  `∑_a λ_a² + ∑_{a < b} (λ_a - λ_b)`, and `∑_{a<b} (λ_a - λ_b) = ∑_a λ_a (n - 1 - 2a)`.
  For non-increasing `λ_i` the second sum is nonnegative, so `c(λ) ≥ ∑_{i,a} λ_{i,a}²`.

## The statement

`UnitaryCasimirShiftStatement ι n p` says: for every Haar measure `μG` on `G` and every test
function `f`, there is a test function `f'` such that

1. for every family `λ` with each `λ_i` non-increasing,

   `∫_G f' · conj(χ_λ) dμG = (1 + c(λ)) · ∫_G f · conj(χ_λ) dμG`;

2. for every `C^∞` function `φ : (ι → Fin n → ℂ) → ℂ` (smooth over `ℝ`) there is a `C^∞`
   function `ψ` with `tsupport ψ ⊆ tsupport φ` and

   `∫_G f' · (φ ∘ χ) dμG = ∫_G f · (ψ ∘ χ) dμG`.

## Mathematical origin

The function `f'` is `f + Ω f`, where `Ω = ∑_m X̃_m X̃^m` is the Casimir operator of the real
trace form `B(X, Y) = ∑_i Re tr(X_i Y_i)` on the Lie algebra `𝔤 = {X | σ_p(X) = -X}`: `X_m` and
`X^m` are bases of `𝔤` dual for `B`, and `X̃ F(g) = d/dt F(g exp(tX))|_{t=0}` is the left-invariant
vector field of `X`. This is the classical device by which Harish-Chandra turns smoothness of a
function into decay of its Fourier coefficients. The following outline explains why the
statement holds; this module does not prove it.

- On `𝔤` the trace `tr(XY)` is real, and the complexification of `𝔤` is `∏_i gl_n(ℂ)` with the
  complex trace form, so `∑_m X_m ⊗ X^m = ∑_i ∑_{a,b} E^{(i)}_{ab} ⊗ E^{(i)}_{ba}`. Hence
  `∑_m tr(A X_m) tr(B X^m) = ∑_i tr(A_i B_i)` (with `tr(A X) = ∑_i tr(A_i X_i)`) and
  `(∑_m X_m A X^m)_i = tr(A_i) · 1` for all `A, B ∈ ∏_i M_n(ℂ)`.
- `G` is unimodular, so each `X̃` is skew-adjoint for `μG` on compactly supported smooth functions,
  and `Ω` is symmetric: `∫ (Ω f) h = ∫ f (Ω h)` for smooth `h`. Moreover `Ω` commutes with complex
  conjugation, since the `X_m` are real.
- Clause 1: the factor `i` of `χ_λ` is the restriction to the `i`-th factor of `G` of the
  character `g ↦ tr π_i(g)` of the irreducible holomorphic representation `π_i` of `GL_n(ℂ)` of
  highest weight `λ_i` (Weyl's character formula and the Jacobi–Trudi identity); it is the sum
  of the diagonal matrix coefficients of `π_i` in a basis. Since the complexification of `𝔤` is `∏_i gl_n(ℂ)`,
  the vector fields, extended complex-linearly, act on it by `X̃ (tr π_i)(g) = tr(π_i(g) dπ_i(X))`.
  Choosing the dual bases inside the factors, `Ω` is the sum of the Casimir operators `Ω_i` of the
  factors, and `Ω_i` applied to `tr π_i` gives `tr(π_i(g) dπ_i(∑_{a,b} E_ab E_ba))`. The Casimir
  element `∑_{a,b} E_ab E_ba` of `gl_n(ℂ)` acts on the irreducible representation `π_i` by the
  scalar `|λ_i + ρ|² - |ρ|²` (Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., §IV.2,
  (4.11), and Proposition 5.28), so the trace is that scalar times `tr π_i(g)`. As `χ_λ` is a
  product of functions of the single factors, `Ω χ_λ = c(λ) χ_λ`, and
  `∫ (Ω f) conj(χ_λ) = ∫ f conj(Ω χ_λ) = c(λ) ∫ f conj(χ_λ)`.
- Clause 2: the coefficients of the characteristic polynomial are polynomials in the power sums
  `P_k(g_i) = tr(g_i^k)` (Newton's identities). From the two identities above,
  `Ω P_k = k n P_k + k ∑_{0<j<k} P_j P_{k-j}` and `∑_m (X̃_m P_k)(X̃^m P_l) = k l P_{k+l}` (in each
  factor). For `X ∈ 𝔤` one has `X^* = -J X J` and, for `g ∈ G`, `J g^* J = g⁻¹`, so
  `conj tr(g^l X) = -tr(X g^{-l})`; and the eigenvalues of `g_i⁻¹` are the conjugates of those of
  `g_i`. By the chain rule for the real derivatives `∂/∂z, ∂/∂z̄` of `φ`, it follows that
  `Ω(φ ∘ χ) = (L φ) ∘ χ` for a second order differential operator `L` on `ι → Fin n → ℂ` whose
  coefficients are polynomials in the coordinates and their conjugates. Then `ψ = φ + L φ` is
  smooth with `tsupport ψ ⊆ tsupport φ`, and `∫ (f + Ω f)(φ ∘ χ) = ∫ f (ψ ∘ χ)`.

Clause 2 is what makes the shift compatible with vanishing conditions on functions of the
characteristic polynomial: if `∫ f (φ ∘ χ) = 0` for all smooth `φ` with `tsupport φ` inside a fixed
set of coefficient families, the same holds for `f'`. Iterating, the character coefficients
`∫ f conj(χ_λ)` are `(1 + c(λ))^{-k}` times those of a test function with the same vanishing
property, for every `k`.
