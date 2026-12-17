import Langlands.Endoscopy.SL2Model
import Langlands.Endoscopy.TateStrip
import Langlands.Endoscopy.TateRecoveryExample

/-! # The SL₂ local coefficient on open-chart tests -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery

namespace Langlands.Endoscopy.SL2

universe u

/-- The two absolutely convergent Jacquet integrals on the open strip,
including a test fixing the scalar uniquely. -/
def TestSectionStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  letI := borel F.Carrierˣ
  letI : BorelSpace F.Carrierˣ := ⟨rfl⟩
  ∀ (χ : Quasicharacter F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : AdditiveHaarMeasure F.Carrier) (s : ℂ),
    (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) → ∀ h : IsSelfDual ψ μ, 0 < s.re → s.re < 1 →
    let γ := tateGamma T χ ψ μ s
    let v := test χ s (unitTest ψ μ h).val
    γ ≠ 0 ∧
    (∀ φ : SchwartzBruhat F.Carrier, SupportedAway (fourierTransform ψ μ φ) →
      let f := test χ s φ
      IsSection χ s f ∧
      (∀ b, Integrable (fun x => f (chart x * chart b)) μ.measure ∧
        intertwine μ f (chart b) = (χ (-1) : ℂ) * translatedZeta ψ μ φ χ s b / γ) ∧
      Integrable (fun b => f (chart b) * ψ.complex (-b)) μ.measure ∧
      Integrable (fun b => intertwine μ f (chart b) * ψ.complex (-b)) μ.measure ∧
      γ * omega ψ μ (intertwine μ f) = omega ψ μ f ∧
      omega ψ μ f = fourierTransform ψ μ φ (-1)) ∧
    omega ψ μ v = 1 ∧ γ * omega ψ μ (intertwine μ v) = 1 ∧
    ∀ c : ℂ, (∀ φ : SchwartzBruhat F.Carrier, SupportedAway (fourierTransform ψ μ φ) →
      c * omega ψ μ (intertwine μ (test χ s φ)) = omega ψ μ (test χ s φ)) ↔ c = γ

end Langlands.Endoscopy.SL2
