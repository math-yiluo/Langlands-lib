import Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegration
import Langlands.Representation.RealReductive.UnitaryCartan
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Characters of `∏_i GL_n(ℂ)` on `∏_i U(p_i, n - p_i)` and the Casimir shift

For `G = productUnitaryGroup ι n p` this file defines the restriction to `G` of the irreducible
holomorphic characters of `∏_i GL_n(ℂ)` (`unitaryCharacter`), through the Jacobi–Trudi formula in
the complete homogeneous symmetric functions of the eigenvalues, and the eigenvalue of the Casimir
operator on them (`unitaryCasimirEigenvalue`). It states (`UnitaryCasimirShiftStatement`) the
consequence of the Casimir operator that is used to obtain the rapid decay of the character
coefficients `∫_G f · conj(χ_λ)` of a test function. It does not prove the statement.
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Polynomial

open scoped ContDiff

noncomputable section

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (p : ι → ℕ)

/-- The complete homogeneous symmetric function `h_k` of the eigenvalues of the factor `g_i`: the
coefficient of `t ^ k` in the power series `det(1 - t g_i)⁻¹`, where `det(1 - t g_i)` is the
reverse of the characteristic polynomial; it is `0` for `k < 0`. -/
def unitaryCompleteSymm (g : productUnitaryGroup ι n p) (i : ι) (k : ℤ) : ℂ :=
  if 0 ≤ k then
    PowerSeries.coeff k.toNat
      ((((unitaryMatrices ι n p g i).charpoly.reverse : ℂ[X]) : PowerSeries ℂ)⁻¹)
  else 0

variable {n} in
/-- The last entry of a weight `μ : Fin n → ℤ`, and `0` when `n = 0`. -/
def lastWeight (μ : Fin n → ℤ) : ℤ :=
  if h : 0 < n then μ ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0

/-- The irreducible character of `∏_i GL_n(ℂ)` with highest weights `λ_i` (each `λ_i`
non-increasing), restricted to `G`: the product over `i` of
`det(g_i) ^ m_i · det (h_{λ_i a - m_i - a + b}(g_i))_{a, b}`, with `m_i = lastWeight (λ i)`
(the Jacobi–Trudi formula for the Schur function of the weight `λ_i - m_i`). -/
def unitaryCharacter (lam : ι → Fin n → ℤ) (g : productUnitaryGroup ι n p) : ℂ :=
  ∏ i, (unitaryMatrices ι n p g i).det ^ lastWeight (lam i) *
    (Matrix.of fun a b : Fin n => unitaryCompleteSymm ι n p g i
      (lam i a - lastWeight (lam i) - (a : ℤ) + (b : ℤ))).det

variable {ι n} in
/-- The eigenvalue `∑_i ∑_a λ_{i a} (λ_{i a} + n - 1 - 2 a)` of the Casimir operator of the trace
form `B(X, Y) = ∑_i Re tr(X_i Y_i)` on the character of highest weights `λ`; for each `i` it is
`|λ_i + ρ|² - |ρ|²` with `ρ_a = (n - 1)/2 - a`. -/
def unitaryCasimirEigenvalue (lam : ι → Fin n → ℤ) : ℝ :=
  ∑ i, ∑ a : Fin n, (lam i a : ℝ) * ((lam i a : ℝ) + (n : ℝ) - 1 - 2 * (a : ℝ))

/-- **The Casimir shift.** For every Haar measure `μG` on `G` and every test function `f` there is
a test function `f'` (namely `f + Ω f`, with `Ω` the Casimir operator of the trace form) such that

* for every family `λ` of non-increasing weights,
  `∫_G f' · conj(χ_λ) = (1 + c(λ)) ∫_G f · conj(χ_λ)`, with `χ_λ = unitaryCharacter ι n p λ` and
  `c(λ) = unitaryCasimirEigenvalue λ`;
* for every smooth function `φ` of the characteristic polynomial coefficients there is a smooth
  `ψ` with `tsupport ψ ⊆ tsupport φ` and `∫_G f' · (φ ∘ χ) = ∫_G f · (ψ ∘ χ)`, where `χ(g)` is the
  family of the coefficients of `X ^ k`, `k < n`, of the characteristic polynomials of the factors
  of `g`. -/
def UnitaryCasimirShiftStatement : Prop :=
  ∀ (μG : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μG]
    (f : productUnitaryGroup ι n p → ℂ), IsTestFunction ι n p f →
    ∃ f' : productUnitaryGroup ι n p → ℂ, IsTestFunction ι n p f' ∧
      (∀ lam : ι → Fin n → ℤ, (∀ i, Antitone (lam i)) →
        ∫ g, f' g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG =
          (1 + (unitaryCasimirEigenvalue lam : ℂ)) *
            ∫ g, f g * starRingEnd ℂ (unitaryCharacter ι n p lam g) ∂μG) ∧
      ∀ φ : (ι → Fin n → ℂ) → ℂ, ContDiff ℝ ∞ φ →
        ∃ ψ : (ι → Fin n → ℂ) → ℂ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ tsupport φ ∧
          ∫ g, f' g * φ (charpolyCoeffs ι n p g) ∂μG =
            ∫ g, f g * ψ (charpolyCoeffs ι n p g) ∂μG

end

end Langlands.RealReductive
