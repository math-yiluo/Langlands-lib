import Langlands.Endoscopy.GenericIntertwining.AdjacentFace
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # Chamber inequalities in even orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight ArthurNormalization
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

/-- The integral matrix cones for the special orthogonal group, and for
full orthogonal Levis containing the standard reflection. For those full
Levis, the matrix cones cover exactly the part of the split center where
the last axis vanishes. -/
def EvenChamberConesStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d),
    ChamberCones (fun t => standardParabolic F t) (standardParabolic F s).M
      (Even.frame m d r hr) (Even.level s r) ∧
    ∀ (hf : Even.FullParabolicStatement.{u}), s.wing = none ∨ s.cuts.last = m →
      let A := Even.fullFrame m d r hr
      let L := Even.fullLevel s r
      let C := parabolicsWithLevi (fun t => Even.fullParabolic hf F t) (Even.fullM s)
      (∀ x ∈ L.splitCenter, x (Fin.last m) = 0 → ∃ P ∈ C, NonnegativeOn A P.P x) ∧
      ∀ P ∈ C, ∀ x ∈ L.splitCenter, NonnegativeOn A P.P x ↔
        x (Fin.last m) = 0 ∧ ∀ β ∈ nilradicalWeights A L P.P, 0 ≤ β x

end Langlands.Endoscopy.GenericIntertwining
