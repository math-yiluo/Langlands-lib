import Langlands.Endoscopy.Generic.OrbitalModel
import Langlands.Endoscopy.Generic.EvenRepresentatives
import Langlands.LocalField.Definitions

/-! # Prepared germs for the even special orthogonal group -/

namespace Langlands.Endoscopy.Generic
open EvenOrthogonal MulAction MeasureTheory HarmonicAnalysis Tempered
universe i v r w

/-- Every nilpotent has a distribution. At a prescribed regular negative simple
matrix, any such distribution can be used unchanged in the prepared germ. -/
def EvenPreparationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
    letI := t2Space_of_finiteDimensional F F
    ∀ (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    letI := evenAdjoint m d
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    ∃ (_ : LocallyCompactSpace G) (_ : SecondCountableTopology G) (_ : NonarchimedeanGroup G)
      (_ : TotallyDisconnectedSpace G) (_ : IsModuleTopology F Y) (_ : ContinuousSMul G Y)
      (_ : SMulCommClass G F Y) (_ : μ.IsMulRightInvariant),
      (∀ y : Y, IsNilpotent y.val → ∃ R, QuotientOrbital μ y R) ∧
      ∀ (X : Y) (R₀ : Distribution Y), IsNilpotent X.val → X.val ^ (2*m) ≠ 0 →
        EvenNegative.{w} m d X.val → QuotientOrbital μ X R₀ →
        ∀ I : Type i, ∃ (O : Type) (_ : Fintype O) (a₀ : O) (x : O → Y)
          (b : ℕ) (χ : Y → Fin b → F) (D : CharacterGerm.{i,0,0,0} I Y O),
          x a₀ = X ∧ (∀ a, IsNilpotent (x a).val ∧ (x a).val ^ (2*m) ≠ 0 ∧
            EvenNegative.{w} m d (x a).val) ∧ χ ⁻¹' {χ 0} = {y : Y | IsNilpotent y.val} ∧
          D.dim = 2*m*(m+1) ∧ D.regular a₀ = R₀ ∧ GermPreparation.{0,i,v,0,0,r} μ D x χ

end Langlands.Endoscopy.Generic
