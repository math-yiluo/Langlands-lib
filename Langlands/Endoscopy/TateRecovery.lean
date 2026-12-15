import Langlands.HarmonicAnalysis.Basic
import Langlands.LocalField.ResidueNormalization
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Tate integrals for translates with Fourier support away from zero

AGIKMS, §2.7, pp. 55–56. The positive kernel is `fourierIntegral`.
The multiplicative measure is formed on the units of the field.
-/

noncomputable section

open MeasureTheory
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.TateRecovery

universe u

variable {F : Type u} [Field F] [TopologicalSpace F]

/-- Right translation in the additive group. -/
def translate (φ : SchwartzBruhat F) (b x : F) : ℂ := φ (x + b)

/-- Compact support disjoint from zero, measured in the ambient field. -/
def SupportedAway (f : F → ℂ) : Prop := HasCompactSupport f ∧ 0 ∉ tsupport f

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

/-- The complex power of the residue-normalized absolute value at a nonzero point. -/
def absPower (x : Fˣ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log (LocalField.residueNormalizedAbsoluteValue F x) : ℂ))

/-- The integrand of `Z(s, χ, f)` relative to `dˣx`. -/
def tateIntegrand (f : F → ℂ) (χ : Quasicharacter F) (s : ℂ) (x : Fˣ) : ℂ :=
  f x * (χ x : ℂ) * absPower x s

/-- The zero extension of `φ̂(x) χ(x)⁻¹ |x|^(-s)`. -/
def auxiliary (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (χ : Quasicharacter F) (s : ℂ) (x : F) : ℂ := by
  classical
  exact if hx : x = 0 then 0 else
    tateIntegrand (fourierTransform ψ μ φ) χ⁻¹ (-s) (Units.mk0 x hx)

variable [MeasurableSpace Fˣ]

/-- Pull `dx` back along the inclusion of `Fˣ`, then weight by `1/|x|`. -/
def multiplicativeMeasure (μ : AdditiveHaarMeasure F) : Measure Fˣ :=
  (μ.measure.comap Units.val).withDensity fun x =>
    ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F x)⁻¹

/-- `Z(1-s, χ⁻¹, φ̂_b)` as an integral on `Fˣ`. -/
def translatedZeta (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (φ : SchwartzBruhat F) (χ : Quasicharacter F) (s : ℂ) (b : F) : ℂ :=
  ∫ x, tateIntegrand (fourierIntegral ψ μ (translate φ b)) χ⁻¹ (1 - s) x
    ∂multiplicativeMeasure μ

end Langlands.Endoscopy.TateRecovery
