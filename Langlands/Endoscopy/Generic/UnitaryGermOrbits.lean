import Langlands.Endoscopy.Generic.UnitaryRepresentatives
import Langlands.Endoscopy.Generic.OrbitScaling

/-! # The nilpotent orbital terms in unitary type -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular QuasiSplitUnitary MulAction MeasureTheory HarmonicAnalysis Tempered TraceCartan
open scoped _root_.Matrix
universe i

/-- Retain both the chosen negative simple matrix and its distribution. -/
def UnitaryGermOrbitsStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) (n+1)
    let Y := lieSpace a (n+1)
    letI := unitaryAdjoint a (n+1)
    ∀ [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
      [μ.IsHaarMeasure] (X : Y) (R₀ : Distribution Y),
      IsNilpotent X.val → X.val ^ n ≠ 0 →
      (∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ X.val = (upper t)ᵀ) →
      QuotientOrbital μ X R₀ → (∀ y : Y, IsNilpotent y.val → ∃ R, QuotientOrbital μ y R) →
      ∀ I : Type i, ∃ (O : Type) (_ : Fintype O) (a₀ : O) (x : O → Y)
        (b : ℕ) (χ : Y → Fin b → F) (D : CharacterGerm.{i,0,0,0} I Y O) (z : D.K → Y),
        x a₀ = X ∧ (∀ j, IsNilpotent (x j).val ∧ (x j).val ^ n ≠ 0 ∧
          ∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ (x j).val = (upper t)ᵀ) ∧
        Continuous χ ∧ (∀ (g : G) y, χ (g • y) = χ y) ∧
        χ ⁻¹' {χ 0} = {y : Y | IsNilpotent y.val} ∧
        D.dim = (n+1) * n ∧ D.regular a₀ = R₀ ∧
        χ ⁻¹' {χ 0} = (⋃ j, orbit G (x j)) ∪ ⋃ j, orbit G (z j) ∧
        (∀ j, IsClosed (χ ⁻¹' {χ 0} \ orbit G (x j))) ∧
        (∀ j k, x j ∈ orbit G (x k) → j = k) ∧ (∀ j k, x j ∉ orbit G (z k)) ∧
        (∀ j k, z j ∈ orbit G (z k) → j = k) ∧
        (∀ j, QuotientOrbital μ (x j) (D.regular j)) ∧
        (∀ j, QuotientOrbital μ (z j) (D.lower j)) ∧
        (∀ j, OrbitModulus F G (x j) D.dim) ∧ (∀ j, OrbitModulus F G (z j) (D.lowerDim j))

end Langlands.Endoscopy.Generic
