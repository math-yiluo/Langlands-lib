import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # Index real test functions for the Harris similitude group -/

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

/-- The two real tests for Kottwitz's trace comparisons under the Harris rank alternative.
Both have Kottwitz's stable orbital values. The first has integer traces at the dual
infinitesimal character and the second has trace `ep / n`. Both vanish spectrally off the dual
infinitesimal character on representations with the inverse central character. -/
def HarrisKottwitzIndexRealTestsStatement [FiniteDimensional L W] : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ → (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  ∃ χ : Subgroup.center G →* ℂˣ,
    HasCentralCharacter σ (D.coefficientRepresentation ρ) χ ∧
    ∀ μ : Measure G₁, IsHaarMeasure μ →
      (∀ γ : G, IsSemisimple D C γ → Nonempty (StableClassMeasures D C μ γ)) ∧
      ∃ f₁ f₂ : TestFunction σ χ,
        HasStableOrbitalValues D C ρ μ f₁.toFun ∧
        HasStableOrbitalValues D C ρ μ f₂.toFun ∧
        ∀ P : RealRepresentation.{u,v,w,h} D C,
          HasCentralCharacter σ P.linearAction χ⁻¹ →
          (¬ HasDualInfinitesimalCharacter D C ρ P →
            P.HasTrace μ f₁.toFun 0 ∧ P.HasTrace μ f₂.toFun 0) ∧
          (HasDualInfinitesimalCharacter D C ρ P → ∃ z : ℤ, P.HasTrace μ f₁.toFun (z : ℂ)) ∧
          (∀ i : ℕ, FiniteDimensional ℂ (relativeCohomology D C ρ P i)) ∧
          P.HasTrace μ f₂.toFun (eulerPoincare D C ρ P / (n : ℂ))

end Langlands.Shimura.KottwitzReal
