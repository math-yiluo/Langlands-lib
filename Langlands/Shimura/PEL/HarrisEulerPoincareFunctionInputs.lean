import Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs

/-! # Euler–Poincaré traces from the tempered spectrum of the Harris similitude group

`HarrisEulerPoincareTemperedExtensionStatement`: let `f` be a test function with
finite-dimensional span under left translation by `K_∞` whose trace on every tempered
representation with central character `χ⁻¹` is the Euler–Poincaré characteristic of its
relative Lie algebra cohomology with coefficients in `ξ`. Then on every representation
with central character `χ⁻¹`, tempered or not, any trace of `f` is equal to that
Euler–Poincaré characteristic. The proposition fixes only the value of a trace; that a
trace exists is the theorem `isTraceClass_integratedTestFunction_of_isFiniteVector` of
`Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace`. It is a proposition derived for the
Harris group from the Grothendieck-group argument of Clozel and Delorme (1985, §3; 1990,
§5). The file states it and does not prove it. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Euler–Poincaré traces pass from the tempered spectrum to all representations: if a
test function with finite-dimensional span under left translation by `K_∞` has trace
`eulerPoincare D C ρ P` on every tempered representation `P` with central character
`χ⁻¹`, then every trace of it on any representation `P` with central character `χ⁻¹`
is `eulerPoincare D C ρ P`. -/
def HarrisEulerPoincareTemperedExtensionStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
    (∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
      P.IsTempered μ → P.HasTrace μ f.toFun (eulerPoincare D C ρ P)) →
    ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
      ∀ c : ℂ, P.HasTrace μ f.toFun c → c = eulerPoincare D C ρ P

end Langlands.Shimura.KottwitzReal
