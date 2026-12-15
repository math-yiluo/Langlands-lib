import Langlands.Endoscopy.TateRecovery
import Langlands.LocalFactor.Abelian.Padic

/-! # Fourier recovery for Tate integrals of translates

AGIKMS, §2.7, pp. 55–56, Lemma 2.7.1 and its proof.
-/

open MeasureTheory
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

/-- The density `dx/|x|` gives a Haar measure on the multiplicative group. -/
def MultiplicativeHaarStatement (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (μ : AdditiveHaarMeasure F) : Prop :=
  (multiplicativeMeasure μ).IsHaarMeasure

/-- On a p-adic field, passing the density into the integrand gives precisely
`PadicAbelian.zeta`, with the same convergence criterion. -/
def PadicZetaStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := borel F.Carrier
  letI := borel F.Carrierˣ
  ∀ (μ : AdditiveHaarMeasure F.Carrier) (f : F.Carrier → ℂ)
      (χ : Quasicharacter F.Carrier) (s : ℂ),
    (Integrable (tateIntegrand f χ s) (multiplicativeMeasure μ) ↔
      Integrable (LocalFactor.PadicAbelian.zetaIntegrand T f χ s) μ.measure) ∧
    (∫ x, tateIntegrand f χ s x ∂multiplicativeMeasure μ) =
      LocalFactor.PadicAbelian.zeta T μ.measure f χ s

/-- Translation by `+b` produces the phase `ψ(-bx)`. -/
def TranslationStatement (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (b : F) : Prop :=
  translate φ b ∈ schwartzBruhatSubmodule F ∧
  ∀ x : F, Integrable (fun y => ψ.complex (y * x) * translate φ b y) μ.measure ∧
    fourierIntegral ψ μ (translate φ b) x =
      fourierTransform ψ μ φ x * ψ.complex (-b * x)

/-- The extension by zero is a test function. The inner Tate integral is
absolutely convergent and equals its Fourier transform at `-b`. -/
def ZetaFourierStatement (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (χ : Quasicharacter F) (s : ℂ) : Prop :=
  IsSelfDual ψ μ → (∀ x : Fˣ, ‖(χ x : ℂ)‖ = 1) →
  SupportedAway (fourierTransform ψ μ φ) →
  let Φ := auxiliary ψ μ φ χ s
  Φ ∈ schwartzBruhatSubmodule F ∧ SupportedAway Φ ∧
  Integrable Φ μ.measure ∧ translatedZeta ψ μ φ χ s ∈ schwartzBruhatSubmodule F ∧
  ∀ b : F, fourierIntegral ψ μ (translate φ b) ∈ schwartzBruhatSubmodule F ∧
    SupportedAway (fourierIntegral ψ μ (translate φ b)) ∧
    Integrable (tateIntegrand (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s))
      (multiplicativeMeasure μ) ∧
    Integrable (fun x => ψ.complex (x * -b) * Φ x) μ.measure ∧
    translatedZeta ψ μ φ χ s b = fourierIntegral ψ μ Φ (-b)

/-- AGIKMS Lemma 2.7.1, including absolute convergence for every complex `s`. -/
def RecoveryStatement (F : Type u) [Field F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [TotallyDisconnectedSpace F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (χ : Quasicharacter F) (s : ℂ) (a : Fˣ) : Prop :=
  IsSelfDual ψ μ → (∀ x : Fˣ, ‖(χ x : ℂ)‖ = 1) →
  SupportedAway (fourierTransform ψ μ φ) →
  let g := fun b : F => translatedZeta ψ μ φ χ s b * ψ.complex ((a : F) * b)
  (∀ b : F, Integrable (tateIntegrand (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s))
    (multiplicativeMeasure μ)) ∧
  Integrable g μ.measure ∧
  (∫ b, g b ∂μ.measure) = auxiliary ψ μ φ χ s a ∧
  auxiliary ψ μ φ χ s a = fourierTransform ψ μ φ a * (χ a : ℂ)⁻¹ * absPower a (-s)

end Langlands.Endoscopy.TateRecovery
