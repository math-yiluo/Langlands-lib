import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRepresentationStatement
import Langlands.Representation.RealReductive.OrbitalIntegral

/-! # The stable orbital sum on the Harris norm-one realization -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Langlands.RealReductive

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "R∞" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C

/-- In the stable orbital sum, the normalized representatives and their
measures can be transported to the norm-one realization. Centralizer masses
are preserved, and all summands have the same scalar character factor. -/
def HarrisNormOneStableOrbitalStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (μ : Measure G₁) (γ : G) (M : StableClassMeasures D C μ γ),
    let e := harrisNormOneSectionEquiv D C
    ∃ m : ∀ i, OrbitalMeasureData (R := S)
        (harrisNormOneMeasure D C μ) (e (normalized σ (M.representatives i))),
      (∀ i, ((m i).centralizer Set.univ) = ((M.orbital i).centralizer Set.univ)) ∧
      ∀ (χ : Subgroup.center G →* ℂˣ) (f : KottwitzReal.TestFunction σ χ)
        (f₀ : (R∞).zeroGroup → ℂ),
        (∀ g : G₁, f₀ (e g) = f.toFun g) →
        stableOrbitalIntegral D C M f.toFun =
          (χ (scalarCentral σ (scale σ γ)) : ℂ) *
            ∑ i, centralizerSign D C (M.representatives i) *
              orbitalIntegralOn (m i) (fun x => f₀ x)

end Langlands.RealReductive.Bridge
