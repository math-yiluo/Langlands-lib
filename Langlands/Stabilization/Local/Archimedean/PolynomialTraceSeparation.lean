import Langlands.Stabilization.Local.Archimedean.WeylTrace

/-! # Separation for spectral coefficients of polynomial growth -/
noncomputable section
open MeasureTheory
namespace Langlands.Stabilization.Local.Archimedean
namespace WeylTrace
variable {F : Type} {S : AffineSpectrum.{0,0,0,0} F} (A : WeylTrace S)

def PolynomialGrowth (u : S.Coeff) : Prop :=
  let _ := A.norm
  ∀ i, Continuous (u i) ∧ ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ x, ‖u i x‖ ≤ C * (1 + ‖x‖) ^ N

/-- Weyl-invariant multipliers on the character image with rapid decay
along each plane and no common zero. -/
def Multipliers : Prop :=
  let _ := A.norm
  ∀ i (x : S.X i), ∃ ρ : S.Coeff, ρ i x ≠ 0 ∧
    (∀ j, Continuous (ρ j) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y, (1 + ‖y‖) ^ N * ‖ρ j y‖ ≤ C) ∧
    (∀ g j y, ρ (g • j) (S.move g j y) = ρ j y) ∧
    ∀ f, ∃ h, S.χ h = ρ * S.χ f

end WeylTrace

/-- Polynomial growth version of the uniqueness in IX.8.4 (3) used at
fixed regular elements in IX.8.7. -/
def PolynomialTraceSeparationStatement : Prop :=
  AffineSeparationStatement.{0,0,0,0} →
  ∀ {F : Type} {S : AffineSpectrum.{0,0,0,0} F} (A : WeylTrace S), A.Multipliers →
    ∀ (u v : S.Coeff) (J : F → ℂ), A.PolynomialGrowth u → A.PolynomialGrowth v →
      S.Symmetric u → S.Symmetric v → S.Represents u J → S.Represents v J → u = v

end Langlands.Stabilization.Local.Archimedean
