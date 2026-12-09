# Weyl orthogonality of the Schur functions on the compact torus: proof

Module `Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurOrthogonalityProof`.

The theorem `Langlands.RealReductive.torusSchurOrthogonality` proves
`Langlands.RealReductive.TorusSchurOrthogonalityStatement ι n` for every finite index type `ι`
and every `n : ℕ`; its binders are those of the statement, `(ι : Type u_1) [Fintype ι] (n : ℕ)`
(the statement's section declares `[DecidableEq ι]`, but the proposition does not use it, so it
is not a parameter; the proof chooses decidable equality on `ι` classically where the expansion
of a product of sums needs it). The statement is in the module
`Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurAnalysis`: for families
`λ, μ : ι → Fin n → ℤ` of non-increasing weights,

`∫_{[0, 2π)^{ι × Fin n}} |V(θ)|² s_λ(θ) conj(s_μ(θ)) dθ = (n!)^{|ι|} (2π)^{|ι| n}` if `λ = μ`,
and `0` otherwise,

with `V = vandermonde ι n`, `s_λ = torusSchurValue ι n λ` and Lebesgue measure on the box
`unitaryAngleBox ι n`. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The auxiliary declarations are in the namespace `Langlands.RealReductive.TorusSchurOrthogonality`.
Write `z_{i,a} = e^{i θ_{i,a}}` (`circlePoint`) and `δ_a = n - 1 - a` for `a : Fin n`.

## Step 1: the bialternant formula on one block

For `x : Fin n → ℝ` the module defines

- `blockVandermonde x = ∏_{k<l} (z_k - z_l)`, so that `vandermonde ι n θ` is, by definition, the
  product over `i` of `blockVandermonde (θ (i, ·))`;
- `blockSchur λ x = (∏_a z_a)^m · s_{λ - m}(z)`, with `m = torusLastWeight λ` and `s` the
  evaluated Jacobi–Trudi determinant `jacobiTrudi ℂ`, so that `torusSchurValue ι n λ θ` is, by
  definition, the product over `i` of `blockSchur (λ i) (θ (i, ·))`;
- `shiftedWeight λ = λ + δ`, and the alternant `blockAlternant α x = det(z_a^{α_b})_{b,a}`, with
  `z_a^{α_b}` written as `e^{i α_b x_a}`.

`exists_blockVandermonde_mul_blockSchur n` gives an integer `c` with `c² = 1` such that

`blockVandermonde x · blockSchur λ x = c · blockAlternant (λ + δ) x`

for every non-increasing `λ : Fin n → ℤ` and every `x`. For `n = 0` all three sides are empty
products or determinants, equal to `1`, and `c = 1`. For `n = m + 1`, the Library's
cross-multiplied bialternant identity `Langlands.GeneralLinear.Spherical.jacobiTrudi_mul_baseAlternant`
(module `Langlands.Representation.RankinSelberg.SymmetricAlternantBridge`; Macdonald, *Symmetric
Functions and Hall Polynomials*, 2nd ed., I.(3.1)) is applied to the non-negative weight
`ν = λ - λ_last` (non-negative because `λ` is non-increasing) and evaluated at `z`
(`RingHom.map_det`). Its base alternant is, by `alternantMatrix_zero`, the row reversal of the
transposed Vandermonde matrix, so its value is `sgn(rev) · det(z_a^b)` (`Matrix.det_permute`,
`Matrix.det_transpose`). The lemma `blockVandermonde_eq` writes
`∏_{k<l} (z_k - z_l) = vandermondeSign n · ∏_{k<l} (z_l - z_k)`, the second product being
Mathlib's `Matrix.det_vandermonde`; here `vandermondeSign n = ∏_{k<l} (-1)`. Finally the factor
`(∏_a z_a)^{λ_last}` multiplies every column `a` of `det(z_a^{ν_b + δ_b})` by `z_a^{λ_last}`
(`Matrix.det_mul_row`, `Finset.prod_zpow`), which turns the exponents into `λ_b + δ_b`
(`circlePoint_zpow`, `circlePoint_pow`). The resulting sign is
`c = vandermondeSign (m+1) · sgn(rev)`, and `c² = 1` because both factors are signs.

## Step 2: the integrand as a sum of characters

Since `|V|² = V · conj(V)` (`Complex.mul_conj'`), the integrand is

`(V s_λ) · conj(V s_μ) = ∏_i (V_i s_{λ_i}) conj(V_i s_{μ_i}) = ∏_i A_{α_i} conj(A_{β_i})`,

with `α_i = λ_i + δ`, `β_i = μ_i + δ` and `A = blockAlternant`; the sign disappears because
`c · conj(c) = c² = 1`. The Leibniz formula (`Matrix.det_apply'`) and
`conj(e^{it}) = e^{-it}` (`star_circlePoint`) give (`blockAlternant_mul_conj`)

`A_α(x) conj(A_β(x)) = ∑_{(σ, τ)} sgn σ sgn τ ∏_a e^{i (α_{σ a} - β_{τ a}) x_a}`,

the sum being over pairs of permutations of `Fin n`; `pairSign (σ, τ) = sgn σ sgn τ`. The
product over `i` of these sums is expanded (`Fintype.prod_sum`) into a sum over families
`p : ι → Perm (Fin n) × Perm (Fin n)` of `∏_i pairSign (p i)` times the character
`θ ↦ ∏_{(i,a)} e^{i K_p(i,a) θ_{i,a}}` of the box, with frequencies
`K_p(i,a) = α_{i, σ_i a} - β_{i, τ_i a}`, `p i = (σ_i, τ_i)`.

## Step 3: integration over the box

Each summand is continuous, hence integrable on the box, whose closure `[0, 2π]^{ι × Fin n}` is
compact (`integrableOn_box`), so the integral of the finite sum is the sum of the integrals
(`integral_finsetSum`). The restriction of the product Lebesgue measure to the box is the product
of the restrictions (`Measure.restrict_pi_pi`), so by Fubini for products
(`integral_fintype_prod_eq_prod`) the integral of a character is the product of the
one-variable integrals (`integral_box_character`). For `k ∈ ℤ`,
`∫_{[0, 2π)} e^{ikt} dt` is `2π` if `k = 0`, and `(e^{2πik} - 1)/(ik) = 0` otherwise
(`integral_circlePoint_Ico`, from `integral_exp_mul_complex` and
`Complex.exp_int_mul_two_pi_mul_I`).

The resulting sum over `p` of `∏_i pairSign (p i) · ∏_{(i,a)} [K_p(i,a) = 0] 2π` is regrouped
block by block (`Fintype.prod_sum` read backwards) into the product over `i` of

`∑_{(σ, τ)} sgn σ sgn τ ∏_a [α_{i, σ a} = β_{i, τ a}] 2π`.

## Step 4: one block

`strictAnti_shiftedWeight`: since `λ_i` is non-increasing, `α_i = λ_i + δ` is strictly
decreasing, and likewise `β_i`. `forall_comp_sub_eq_zero_iff`: for strictly decreasing
`α, β : Fin n → ℤ`, `α ∘ σ = β ∘ τ` holds exactly when `α = β` and `σ = τ`. Indeed
`α ∘ σ = β ∘ τ` gives `range α = range β`, and two strictly decreasing functions on `Fin n` with
the same range are equal (`StrictAnti.range_inj_of_wellFoundedGT`); then `σ = τ` because `α` is
injective. Hence (`sum_pairSign_delta`) the block sum is `n! (2π)^n` if `α_i = β_i`, the `n!`
diagonal pairs `(σ, σ)` having sign product `1` (`pairSign_diag`, `Fintype.card_perm`), and `0`
otherwise. Since `λ_i + δ = μ_i + δ` exactly when `λ_i = μ_i` (`shiftedWeight_inj`), the product
over `i` is `(n! (2π)^n)^{|ι|} = (n!)^{|ι|} (2π)^{|ι| n}` if `λ = μ`, and `0` otherwise
(`Fintype.prod_ite_zero`).
