import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # Order-zero Schwartz decay of discrete-series coefficients on the Harris norm-one group -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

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

/-- The squared Hilbert–Schmidt norm `∑ᵢⱼ |γᵢⱼ|²` of the matrix of a Harris real point at the
distinguished real place, the place where the Hermitian form has signature `(n - 1, 1)`. -/
def harrisDistinguishedHeight (γ : G) : ℝ :=
  ∑ i, ∑ j, ‖pointMatrices D C γ C.distinguished i j‖ ^ 2

/-- The `K_∞`-finite matrix coefficients of a discrete series of the Harris norm-one group satisfy
Harish-Chandra's order-zero Schwartz estimates. For each real `s` the bound is a constant times
`H(g)^{-(n-1)/2} (1 + log H(g))^{-s}`, where `H` is the distinguished height. -/
def HarrisNormOneCoefficientDecayStatement : Prop :=
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, P.IsDiscreteSeries μ →
  ∀ (x y : P.finitePart.toSubmodule) (s : ℝ), ∃ M : ℝ, ∀ g : G₁,
    ‖⟪(x : P.Space), P.action g.val (y : P.Space)⟫_ℂ‖ ≤
      M * harrisDistinguishedHeight D C g.val ^ (-(((n : ℝ) - 1) / 2)) *
        (1 + Real.log (harrisDistinguishedHeight D C g.val)) ^ (-s)

end Langlands.Shimura.KottwitzReal
