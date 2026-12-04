import Langlands.AbelianScheme.ComplexAppellHumbertStatement
import Langlands.AbelianScheme.ComplexAmpleWeilFormStatement

/-! # Positive Riemann Weil forms of ample line bundles from Appell–Humbert data -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard PolarizedFiniteLevel

namespace ComplexIntegralAlternatingForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)}

/-- The negative `-E` of an integral alternating form with `E(i x, x) > 0` for
`x ≠ 0` is a Riemann form: `(-E)(x, i x) = E(i x, x)`. -/
def negRiemannForm (F : ComplexIntegralAlternatingForm Λ)
    (hpos : ∀ x : Fin d → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x) :
    ComplexRiemannForm Λ where
  integralForm := -F.integralForm
  realForm := -F.realForm
  integral_agreement v w := by
    simp [F.integral_agreement v w]
  alternating := F.alternating.neg
  complex_invariant x y := by
    simp [F.complex_invariant x y]
  positive x hx := by
    have h := F.alternating.neg_eq (Complex.I • x) x
    simp only [LinearMap.neg_apply]
    rw [← h, neg_neg]
    exact hpos x hx

@[simp]
theorem negRiemannForm_integralForm (F : ComplexIntegralAlternatingForm Λ)
    (hpos : ∀ x : Fin d → ℂ, x ≠ 0 → 0 < F.realForm (Complex.I • x) x) :
    (F.negRiemannForm hpos).integralForm = -F.integralForm :=
  rfl

end ComplexIntegralAlternatingForm

/-- Reversing the sign of both the exponent and the integral form leaves the
finite Weil values unchanged. -/
theorem isComplexWeilForm_neg (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase}
    (u : ComplexExponential A) (W : DualWitness A) (ε : ℤ) (lam : A ⟶ W.dual P)
    (E : LinearMap.BilinForm ℤ u.periodLattice) (h : IsComplexWeilForm P u W ε lam E) :
    IsComplexWeilForm P u W (-ε) lam (-E) := by
  intro n hn x y
  rw [h n hn x y]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-ε : ℤ) : ℂ) / n) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) / n))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hexp, LinearMap.neg_apply, LinearMap.neg_apply, zpow_neg, inv_zpow, inv_inv]

/-- Appell–Humbert existence, the Weil formula for Appell–Humbert data and the
positivity of the Hermitian form of an ample line bundle give, for every ample
line bundle, a positive Riemann form `R = -E` computing its finite Weil values,
with the sign `-σ`. -/
theorem complexAmpleWeilForm_of_appellHumbert
    (hExistence : ComplexAppellHumbertExistenceStatement)
    (hWeil : ComplexAppellHumbertWeilStatement)
    (hPositive : ComplexAppellHumbertAmplePositiveStatement) :
    ComplexAmpleWeilFormStatement := by
  obtain ⟨σ, hσ, hW⟩ := hWeil
  refine ⟨-σ, ?_, ?_⟩
  · rcases hσ with h | h
    · right
      rw [h]
    · left
      rw [h, neg_neg]
  intro P A u W L hL
  obtain ⟨F, α, c, hc⟩ := hExistence A u L
  refine ⟨F.negRiemannForm (hPositive A u L hL F α c hc), ?_⟩
  rw [ComplexIntegralAlternatingForm.negRiemannForm_integralForm]
  exact isComplexWeilForm_neg P u W σ _ _ (hW P A u W L hL F α c hc)

end Langlands.AbelianScheme
