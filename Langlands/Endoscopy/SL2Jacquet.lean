import Langlands.Endoscopy.SL2Family
import Langlands.Endoscopy.TateRecoveryExample

/-! # Continuation of the Jacquet integral by a unipotent difference -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SplitExistence
open Langlands.Endoscopy.TateRecovery

namespace Langlands.Endoscopy.SL2

universe u

variable {F : Type u} [Field F] [TopologicalSpace F]

/-- The difference annihilates the closed cell of an induced section. -/
def difference (t : F) (f : G F → ℂ) (g : G F) : ℂ := f g - f (g * sl2Upper t)

theorem exists_shift (ψ : UnitaryAdditiveCharacter F) : ∃ t, ψ.complex t ≠ 1 := by
  by_contra! h
  apply ψ.nontrivial
  ext t
  exact h t

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

/-- The Jacquet functional computed by a compact integral. -/
def stableOmega (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (f : G F → ℂ) : ℂ :=
  let t := (exists_shift ψ).choose
  omega ψ μ (difference t f) / (1 - ψ.complex t)

/-- The stable Jacquet functional, its analytic dependence, and reduction of
an arbitrary section to a test with Fourier support away from zero. -/
def JacquetStatement (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F] (χ : Quasicharacter F)
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F) : Prop :=
  IsSelfDual ψ μ →
  (∀ (s : ℂ) (f : G F → ℂ), IsSection χ s f →
    (∀ t : F, ∃ φ : SchwartzBruhat F, difference t f = test χ s φ ∧
      SupportedAway (fourierTransform ψ μ φ)) ∧
    (∀ t : F, omega ψ μ (difference t f) = (1 - ψ.complex t) * stableOmega ψ μ f) ∧
    (Integrable (fun b => f (chart b) * ψ.complex (-b)) μ.measure →
      stableOmega ψ μ f = omega ψ μ f) ∧
    ∀ t : F, stableOmega ψ μ (fun g => f (g * sl2Upper t)) = ψ.complex t * stableOmega ψ μ f) ∧
  (∀ s : ℂ, ∃ ℓ : Sections χ s →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧
    ∀ v, ℓ v = stableOmega ψ μ (sectionValue v)) ∧
  ∀ f, IsFamily χ f → AnalyticOnNhd ℂ (fun s => stableOmega ψ μ (f s)) Set.univ

end Langlands.Endoscopy.SL2
