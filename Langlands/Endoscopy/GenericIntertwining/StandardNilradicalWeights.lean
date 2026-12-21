import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # Standard nilradical weights in split types B and C and in unitary groups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

/-- For the standard parabolics of the indicated p-adic groups the positive
weight test in the matrix frame gives exactly the nonzero restrictions of
positive absolute coroots. -/
def StandardNilradicalWeightsStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ) (c : Cuts n),
    nilradicalWeights (BC.frame F b n) (BC.level b c) (SplitBC.standardParabolic (b := b) F c).P =
      positiveWeights (BC.level b c)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (b : SplitBC.Family) (n : ℕ) (c : Cuts n),
    nilradicalWeights (Unitary.frame F E b n) (Unitary.level b c)
      (QuasiSplitUnitary.standardParabolic F E b c).P = positiveWeights (Unitary.level b c))

end Langlands.Endoscopy.GenericIntertwining
