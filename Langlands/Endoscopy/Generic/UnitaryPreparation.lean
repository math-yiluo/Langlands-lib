import Langlands.Endoscopy.Generic.OrbitalModel
import Langlands.Endoscopy.Generic.UnitaryRepresentatives

/-! # Prepared germs for the quasi-split unitary group -/

namespace Langlands.Endoscopy.Generic
open UnitaryRegular QuasiSplitUnitary MulAction MeasureTheory HarmonicAnalysis Tempered TraceCartan
open scoped _root_.Matrix
universe i v r

/-- Every nilpotent has a distribution. At a prescribed regular negative simple
matrix, any such distribution can be used unchanged in the prepared germ. -/
def UnitaryPreparationStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) (n+1)
    let Y := lieSpace a (n+1)
    letI := unitaryAdjoint a (n+1)
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    ∃ (_ : LocallyCompactSpace G) (_ : SecondCountableTopology G) (_ : NonarchimedeanGroup G)
      (_ : TotallyDisconnectedSpace G) (_ : IsModuleTopology F Y) (_ : ContinuousSMul G Y)
      (_ : SMulCommClass G F Y) (_ : μ.IsMulRightInvariant),
      (∀ y : Y, IsNilpotent y.val → ∃ R, QuotientOrbital μ y R) ∧
      ∀ (X : Y) (R₀ : Distribution Y), IsNilpotent X.val → X.val ^ n ≠ 0 →
        (∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ X.val = (upper t)ᵀ) → QuotientOrbital μ X R₀ →
        ∀ I : Type i, ∃ (O : Type) (_ : Fintype O) (a₀ : O) (x : O → Y)
          (b : ℕ) (χ : Y → Fin b → F) (D : CharacterGerm.{i,0,0,0} I Y O),
          x a₀ = X ∧ (∀ j, IsNilpotent (x j).val ∧ (x j).val ^ n ≠ 0 ∧
            ∃ t : Fin n → Extension a, (∀ k, t k ≠ 0) ∧ (x j).val = (upper t)ᵀ) ∧
          χ ⁻¹' {χ 0} = {y : Y | IsNilpotent y.val} ∧ D.dim = (n+1)*n ∧ D.regular a₀ = R₀ ∧
          GermPreparation.{0,i,v,0,0,r} μ D x χ

end Langlands.Endoscopy.Generic
