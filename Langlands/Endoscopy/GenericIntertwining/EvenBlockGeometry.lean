import Langlands.Endoscopy.GenericIntertwining.ClassicalCorootLabels
import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrences
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter
import Langlands.Endoscopy.Classical.TitsEvenAction

/-! # Restricted standard weights of the even orthogonal flag -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight CentralBlocks ArtinBlocks GLBlocks
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (wingAxis)
open scoped Classical

universe u v

/-- The flag chart reads off the zero fibre, the signed standard lines of
an interval and the corresponding block cocharacter up to orientation. -/
def EvenBlockGeometryStatement : Prop :=
  ∀ {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
    {m : ℕ} {d : Fˣ} (s : StandardFlag m d) (r : K),
    let c := Even.chartCuts s
    let L := Even.level s r
    let a := wingAxis s r
    (∀ i, (coord L i = 0 ↔ c.last ≤ i.val) ∧
      (restrict L (axis i) = 0 ↔ c.last ≤ i.val)) ∧
    (standardLines L 0).card = 2 * (m + 1 - c.last) ∧
    ∀ (k : c.ends) (i : Fin (m + 1)), c.start k ≤ i.val → i.val < k.val →
      (∃ e : Fin (c.width k) ≃ ↥(standardLines L (restrict L (a i))),
        ∀ j, (e j).val = a (slot c k j)) ∧
      (block L i = ∑ j, a (slot c k j) ∨ block L i = -∑ j, a (slot c k j))

end Langlands.Endoscopy.GenericIntertwining
