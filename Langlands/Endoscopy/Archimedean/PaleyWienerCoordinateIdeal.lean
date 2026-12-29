import Langlands.Endoscopy.Archimedean.PaleyWienerSpace
import Langlands.Endoscopy.Archimedean.PaleyWienerDivision

/-! # The kernel of restriction to a coordinate subspace -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

/-- A common space of twist parameters with a size attached to each index. -/
def uniformData {I : Type*} (n : ℕ) (d : I → ℝ≥0) : Data I where
  dim _ := n
  maxDim := n
  dim_le _ := le_rfl
  size := d

/-- Simultaneous division by coordinate functions, with an arbitrarily small
increase of the common exponential type and uniform bounds across the indices. -/
def PaleyWienerCoordinateIdealStatement : Prop :=
  ∀ {I : Type*} (n : ℕ) (d : I → ℝ≥0) (t : Finset (Fin n)) (r s : ℝ),
    0 ≤ r → r < s → ∀ f : I → Parameter n → ℂ, (uniformData n d).Full r f →
      ((∀ i (z : Parameter n), (∀ j ∈ t, z j = 0) → f i z = 0) ↔
        ∃ q : Fin n → I → Parameter n → ℂ, (∀ j, (uniformData n d).Full s (q j)) ∧
          ∀ i z, f i z = ∑ j ∈ t, z j * q j i z)

end Langlands.Endoscopy.Archimedean.PW
