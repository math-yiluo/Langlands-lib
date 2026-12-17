import Langlands.Endoscopy.Weighted.WeightHull

/-! # Projected weights and the section of the Levi flats -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily
open scoped RealInnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Avoid the finitely many proper sums of the projection space and a Levi flat. -/
def IsTransverseOffset (R : Finset E) (b a : Submodule ℝ E) (ξ : E) : Prop :=
  ξ ∈ a ⊓ bᗮ ∧ ∀ L ∈ leviSpaces R a, ξ ∈ b ⊔ L → b ⊔ L = a

/-- The face selected by `Q` is given by the chambers refining its signs. -/
def leviFaceWeight (R : Finset E) (a L : Submodule ℝ E)
    (Y : Finset E → a) (Q : Finset E) : ℝ :=
  projectedWeight (a ⊓ Lᗮ)
    (fun S : {S : parabolics R a // Q ⊆ S.val} => (Y S.val.val : E))

/-- Descent of a positive orthogonal set by projection. The central
space `z` of the twisted ambient datum can be smaller than that of `R`. -/
def WeightProjectionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a b z : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    z ≤ centralSpace R → z ≤ b → b ≤ a →
    (∃ ξ, IsTransverseOffset R b a ξ) ∧
      ∀ ξ, IsTransverseOffset R b a ξ →
        ∀ (Y : Finset E → a), IsPositiveOrthogonalSet R a Y →
          projectedWeight (b ⊓ zᗮ) (fun S : parabolics R a => (Y S.val : E)) =
            ∑ L ∈ leviSpaces R a, dDescent b z a L *
              leviFaceWeight R a L Y (descentSection R b z ξ L)

end Langlands.Endoscopy.Weighted
