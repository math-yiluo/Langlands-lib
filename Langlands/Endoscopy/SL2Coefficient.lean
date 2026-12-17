import Langlands.Endoscopy.SL2Continuation
import Langlands.Endoscopy.SL2Jacquet

/-! # The rank-one local coefficient on the full principal series -/

noncomputable section

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery
open scoped Topology

namespace Langlands.Endoscopy.SL2

universe u

/-- The defining comparison on every holomorphic family, in punctured germs. -/
def IsLocalCoefficient {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    (χ : @Quasicharacter F.Carrier _ T.topology)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (C : ℂ → ℂ) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := borel F.Carrier
  MeromorphicOn C Set.univ ∧ ∀ f, IsFamily χ f → ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
    C s * stableOmega ψ μ (continuedJ T χ μ s (f s)) = stableOmega ψ μ (f s)

/-- AGIKMS Proposition 2.7.3, including the strip, the identity with Euler
factors cleared and uniqueness in the sense of meromorphic germs. -/
def CoefficientStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (χ : Quasicharacter F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : AdditiveHaarMeasure F.Carrier),
    (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) → IsSelfDual ψ μ →
    let γ := tateGamma T χ ψ μ
    (∀ s : ℂ, 0 < s.re → s.re < 1 → γ s ≠ 0 ∧
      (∀ f, IsSection χ s f →
        Integrable (fun b => f (chart b) * ψ.complex (-b)) μ.measure ∧
        stableOmega ψ μ f = omega ψ μ f ∧
        γ s * stableOmega ψ μ (intertwine μ f) = omega ψ μ f) ∧
      ∀ c : ℂ, (∀ f, IsSection χ s f → c * stableOmega ψ μ (intertwine μ f) =
        omega ψ μ f) ↔ c = γ s) ∧
    (∀ s f, IsSection χ s f →
      epsilon T χ ψ μ.measure s * stableOmega ψ μ (regularizedJ T χ μ s f) =
        (lFactor T χ⁻¹ (1 - s))⁻¹ * stableOmega ψ μ f) ∧
    (∀ f, IsFamily χ f →
      MeromorphicOn (fun s => stableOmega ψ μ (continuedJ T χ μ s (f s))) Set.univ) ∧
    IsLocalCoefficient T χ ψ μ γ ∧
    ∀ C, IsLocalCoefficient T χ ψ μ C → ∀ z : ℂ, C =ᶠ[𝓝[≠] z] γ

end Langlands.Endoscopy.SL2
