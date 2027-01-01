import Langlands.Stabilization.Local.WeightedReal.RationalWeight
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Uniform analytic bounds for the scalar factors at a real place -/

noncomputable section

open Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u

/-- The optional gamma factor at a real root with shift `N = 0` or `N = 1`. -/
def realGammaFactor (N : ℕ) (z : ℂ) : ℂ :=
  Complex.Gamma ((z + N) / 2) / Complex.Gamma ((z + N + 1) / 2)

/-- A scale controlling both the strip width and the growth of the regularized
opposite-root quotient. Scale zero allows the whole plane. -/
def HasRootStrip (r s : ℂ → ℂ) (B : ℝ) : Prop :=
  0 ≤ B ∧ IsOppositePair r s ∧ ∀ z : ℂ, B * |z.re| ≤ 1 →
    AnalyticAt ℂ (axisRatio r s) z ∧ ‖axisRatio r s z‖ ≤ Real.exp (B * |z.re|)

/-- Scales for real root normalizers, their affine substitutions and products,
and the resulting uniform estimate at the half shifts of all base parameters. -/
def RealRootStripStatement : Prop :=
  (∀ c : ℂ, c ≠ 0 → HasRootStrip (fun _ => c) (fun _ => conj c) 0) ∧
  (∀ a : ℝ, HasRootStrip (fun z => ((a : ℂ) + z)⁻¹) (fun z => ((a : ℂ) - z)⁻¹)
    (4 / |a|)) ∧
  (∀ N : ℕ, N ≤ 1 → HasRootStrip (realGammaFactor N) (fun z => realGammaFactor N (-z)) 8) ∧
  (∀ (r s : ℂ → ℂ) (B : ℝ), HasRootStrip r s B → ∀ b t : ℝ, b ≠ 0 →
    HasRootStrip (fun z => r (axis t + b * z)) (fun z => s (axis t + b * z)) (B * |b|)) ∧
  (∀ {ι : Type u} (A : Finset ι) (r s : ι → ℂ → ℂ) (B : ι → ℝ),
    (∀ i ∈ A, HasRootStrip (r i) (s i) (B i)) →
    HasRootStrip (fun z => ∏ i ∈ A, r i z) (fun z => ∏ i ∈ A, s i z) (∑ i ∈ A, B i)) ∧
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Submodule ℝ E) (A : Finset E) (r s : E → ℂ → ℂ) (B : E → ℝ),
    (∀ α ∈ A, HasRootStrip (r α) (s α) (B α)) →
    ∀ (ξ : StrongDual ℝ a) (L : ℝ), 0 < L →
    (∀ α ∈ A, B α * |ξ (restrictedRoot a α)| ≤ L) →
    ∀ x, HasHalfShiftBound a A r s x ξ L⁻¹

end Langlands.Stabilization.Local.WeightedReal
