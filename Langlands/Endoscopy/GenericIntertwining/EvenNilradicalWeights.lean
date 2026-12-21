import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # Standard nilradical weights of quasi-split even orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization
open EvenOrthogonal (StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u r

/-- For every choice of the splitting root and standard flag, the matrix test
for nilradical weights computes the nonzero positive restrictions, in both the
special and full even orthogonal groups. The full group uses the split centre
of the connected Levi. -/
def EvenNilradicalWeightsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type r) [Field K] [CharZero K] [Algebra F.Carrier K] (ρ : K)
    (hρ : ρ ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d),
    nilradicalWeights (Even.frame m d ρ hρ) (Even.level s ρ)
      (EvenOrthogonal.MatrixModel.standardParabolic F s).P = positiveWeights (Even.level s ρ) ∧
    nilradicalWeights (Even.fullFrame m d ρ hρ) (Even.fullLevel s ρ)
      (Even.fullP s) = positiveWeights (Even.fullLevel s ρ)

end Langlands.Endoscopy.GenericIntertwining
