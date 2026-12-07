import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction

/-! # Tempered characters determine the regular orbital integrals of a coefficient plus tests -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Let `b(g) = d ⟪x, P₀(g⁻¹) x⟫` be the normalized inverse coefficient of a discrete series
`P₀` with central character `χ⁻¹`, and consider a finite combination `t b + ∑_f a_f f` of `b`
and of restrictions to the norm-one group of centrally covariant compact tests `f`. If for
every tempered `P` with central character `χ⁻¹` and every regular character function `Θ`
of `P` the same combination of the pairings `∫ b Θ dμ` and `∫ f Θ dμ` vanishes, then at
every regular semisimple `γ`, for all supplied centralizer and quotient measures, the same
combination of the regular orbital integrals of `b` and of the tests `f` vanishes. -/
def HarrisNormOneCoefficientOrbitalVanishingStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (x : P₀.finitePart.toSubmodule) (d : ℝ),
    P₀.IsDiscreteSeries μ → HasCentralCharacter σ P₀.linearAction χ⁻¹ →
    P₀.IsNormalizedInverseCoefficient μ x d →
    let b : G₁ → ℂ := fun g => (d : ℂ) * ⟪(x : P₀.Space), P₀.action g.val⁻¹ (x : P₀.Space)⟫_ℂ
  ∀ (t : ℂ) (a : {f : TestFunction σ χ // IsCentrallyCovariant D f} →₀ ℂ),
    (∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
      P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.IsRegularCharacterFunction μ χ Θ →
      t * (∫ g : G₁, b g * Θ g.val ∂μ) +
        a.sum (fun f s => s * ∫ g : G₁, f.val.toFun g.val * Θ g.val ∂μ) = 0) →
  ∀ γ : G, IsRegularSemisimple D C γ →
  ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
    t * orbitalIntegral (normalized σ γ) O.quotient b +
      a.sum (fun f s => s * orbitalIntegral (normalized σ γ) O.quotient
        (fun g : G₁ => f.val.toFun g.val)) = 0

end Langlands.Shimura.KottwitzReal
