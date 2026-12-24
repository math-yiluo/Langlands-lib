import Langlands.Endoscopy.Weighted.FaceDescent

/-! # Projecting a centralizer height system to a finer arrangement -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily
universe e

/-- Project from the centralizer to the twisted Levi space, allowing different
root sets. A projected value on a face may be computed in any chamber above
the corresponding centralizer face. -/
def ProjectedChambersStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsLeviSpace R' b →
    IsRootSet R → IsLeviSpace R a → b ≤ a →
    (∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β) →
    ∀ H : Finset E → a, IsPositiveOrthogonalSet R a (-H) →
    ∃ T : Finset E → b, IsPositiveOrthogonalSet R' b (-T) ∧ HeightsUnder R' R b a T H ∧
      ∀ (D : FaceSections R' R b a), ∀ Q ∈ faces R' b,
      ∀ P ∈ parabolics R' b, Q ⊆ P → ∀ S ∈ parabolics R a, posSet R (D.x Q) ⊆ S →
        (faceSpace R' b Q).starProjection (T P : E) =
          (faceSpace R' b Q).starProjection (H S : E)

end Langlands.Endoscopy.Weighted.ChamberWeight
