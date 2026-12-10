import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRepresentationStatement
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension

/-! # Extension of smooth tests on the Harris norm-one realization -/

noncomputable section

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.LinearLieGroup
open scoped Manifold ContDiff

namespace Langlands.RealReductive.Bridge

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C

/-- A smooth compactly supported function on the norm-one realization extends
with the split-centre covariance of the coefficient character. -/
def HarrisNormOneTestFunctionStatement [FiniteDimensional L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ → (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ (χ : Subgroup.center G →* ℂˣ), KottwitzReal.HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ f : (R).zeroGroup → ℂ,
    (letI := moduleNormedRing (SimilitudeAmbient A)
     letI := moduleNormedAlgebra (SimilitudeAmbient A)
     letI := (S).expChartedSpace
     ContMDiff 𝓘(ℝ, (S).lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) →
    HasCompactSupport f →
    ∃ F : KottwitzReal.TestFunction σ χ,
      ∀ g : normOne σ, f (harrisNormOneSectionEquiv D C g) = F.toFun g

end Langlands.RealReductive.Bridge
