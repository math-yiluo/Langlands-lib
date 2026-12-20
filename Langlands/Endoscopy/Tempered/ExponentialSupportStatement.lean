import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Langlands.Group.GL.UpperUnipotent
import Langlands.Group.GL.LowerBlockLocalizationCoordinates
import Mathlib.RingTheory.Nilpotent.Exp

/-! # Triangular directions in an ultrametric exponential chart -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace GeneralLinear

universe u

/-- On a common neighborhood, the support of `exp X - 1` lies in a given
transitive relation exactly when the support of `X` does. In particular the
exponential detects strictly upper and lower triangular directions. -/
def ExponentialSupportStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] (n : ℕ),
    (∀ X : Matrix (Fin n) (Fin n) F, IsNilpotent X → exp X = IsNilpotent.exp X) ∧
    (∀ (g : GeneralLinear n F) (X : Matrix (Fin n) (Fin n) F),
      exp (g.val * X * (g⁻¹).val) = g.val * exp X * (g⁻¹).val) ∧
    ∀ᶠ X : Matrix (Fin n) (Fin n) F in 𝓝 0,
      (∀ R : Fin n → Fin n → Prop, (∀ i j k, R i j → R j k → R i k) →
        ((∀ i j, ¬ R i j → (exp X - 1) i j = 0) ↔ (∀ i j, ¬ R i j → X i j = 0))) ∧
      ∀ g : GeneralLinear n F, g.val = exp X →
        (g ∈ upperUnipotent n F ↔ ∀ i j, j ≤ i → X i j = 0) ∧
        (g ∈ lowerTriangularSubgroup n F ↔ ∀ i j, i < j → X i j = 0)

end Langlands.Endoscopy.Tempered
