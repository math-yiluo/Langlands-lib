import Langlands.Endoscopy.Generic.EvenRepresentatives
import Langlands.Endoscopy.Generic.OrbitScaling

/-! # The nilpotent orbital terms in even orthogonal type -/

namespace Langlands.Endoscopy.Generic
open EvenOrthogonal MulAction MeasureTheory HarmonicAnalysis Tempered
universe i v

/-- Retain both the chosen negative simple matrix and its distribution. -/
def EvenGermOrbitsStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    letI := evenAdjoint m d
    ∀ [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
      [μ.IsHaarMeasure] (X : Y) (R₀ : Distribution Y),
      IsNilpotent X.val → X.val ^ (2*m) ≠ 0 → EvenNegative.{v} m d X.val →
      QuotientOrbital μ X R₀ → (∀ y : Y, IsNilpotent y.val → ∃ R, QuotientOrbital μ y R) →
      ∀ I : Type i, ∃ (O : Type) (_ : Fintype O) (a₀ : O) (x : O → Y)
        (b : ℕ) (χ : Y → Fin b → F) (D : CharacterGerm.{i,0,0,0} I Y O) (z : D.K → Y),
        x a₀ = X ∧ (∀ a, IsNilpotent (x a).val ∧ (x a).val ^ (2*m) ≠ 0 ∧
          EvenNegative.{v} m d (x a).val) ∧
        Continuous χ ∧ (∀ (g : G) y, χ (g • y) = χ y) ∧
        χ ⁻¹' {χ 0} = {y : Y | IsNilpotent y.val} ∧
        D.dim = 2 * m * (m + 1) ∧ D.regular a₀ = R₀ ∧
        χ ⁻¹' {χ 0} = (⋃ a, orbit G (x a)) ∪ ⋃ j, orbit G (z j) ∧
        (∀ a, IsClosed (χ ⁻¹' {χ 0} \ orbit G (x a))) ∧
        (∀ a b, x a ∈ orbit G (x b) → a = b) ∧ (∀ a j, x a ∉ orbit G (z j)) ∧
        (∀ j k, z j ∈ orbit G (z k) → j = k) ∧
        (∀ a, QuotientOrbital μ (x a) (D.regular a)) ∧
        (∀ j, QuotientOrbital μ (z j) (D.lower j)) ∧
        (∀ a, OrbitModulus F G (x a) D.dim) ∧ (∀ j, OrbitModulus F G (z j) (D.lowerDim j))

end Langlands.Endoscopy.Generic
