import Langlands.Endoscopy.Weighted.ProjectedChambers
import Langlands.Endoscopy.Weighted.InnerOrbit

/-! # Descent with independent ambient and centralizer heights -/

noncomputable section
open Classical
namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily
universe e
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Type} [Fintype Ω]

/-- Fix one chamber above each face. Only used at actual faces of a root set. -/
def chamberAbove (R : Finset E) (a : Submodule ℝ E) (Q : Finset E) : Finset E :=
  Classical.epsilon fun P => P ∈ parabolics R a ∧ Q ⊆ P

/-- The ambient height less the centralizer height, projected to the ambient face. -/
def relativeChange (R' R : Finset E) (b a : Submodule ℝ E)
    (K : Finset E → b) (H : Finset E → a) (Q V : Finset E) : E :=
  (faceSpace R' b Q).starProjection
    ((K (chamberAbove R' b Q) : E) - (H (chamberAbove R a V) : E))

/-- Contribution of a selected centralizer face before the descent coefficient. -/
def relativeWeight (R' R : Finset E) (b a : Submodule ℝ E)
    (K : Finset E → b) (H : Finset E → a) (α : Ω → E) (t : Ω → ℝ)
    (Q V : Finset E) (f : E → ℂ) : ℂ :=
  retainedWeight R a H α t V * f (relativeChange R' R b a K H Q V)

/-- A single system of separating functions works with all choices of sections
and both height systems. -/
def RelativeExpansionStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsLeviSpace R' b →
    IsRootSet R → IsLeviSpace R a → b ≤ a →
    (∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β) →
    ∃ f, SeparateHeights R' b f ∧ ∀ (D : FaceSections R' R b a)
      (K : Finset E → b) (H : Finset E → a), IsPositiveOrthogonalSet R' b (-K) →
      IsPositiveOrthogonalSet R a (-H) →
      ∀ (Ω : Type) [Fintype Ω] (β α : Ω → E) (c : Ω → ℝ), ProjectsRoots R' R b β α c →
      ∀ t : Ω → ℝ, twistedWeight R' b (modified b K β (c * t)) =
        ∑ Q ∈ faces R' b, ∑ L ∈ D.support Q,
          (dDescent b (centralSpace (leviRoots R' Q)) a L : ℂ) *
            relativeWeight R' R b a K H α t Q (D.selected Q L) (f Q)

/-- Invariance under compatible translations of the two height systems. -/
def RelativeTranslationStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsRootSet R → IsLeviSpace R a →
    ∀ Q ∈ faces R' b, ∀ V ∈ faces R a, ∀ (K K' : Finset E → b) (H H' : Finset E → a),
    IsPositiveOrthogonalSet R a (-H) → IsPositiveOrthogonalSet R a (-H') →
    ∀ d : a, (∀ S ∈ parabolics R a, H' S = d + H S) →
    (∀ P ∈ parabolics R' b, K' P = b.orthogonalProjectionOnto (d : E) + K P) →
    ∀ (Ω : Type) [Fintype Ω] (α : Ω → E) (t : Ω → ℝ) (f : E → ℂ),
      relativeWeight R' R b a K' H' α t Q V f = relativeWeight R' R b a K H α t Q V f

/-- Only the chambers above the centralizer face enter its retained weight. -/
def RelativeRestrictionStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R →
    ∀ Q, ∀ V ∈ faces R a, ∀ (K : Finset E → b) (H H₀ : Finset E → a),
    (∀ S ∈ parabolics R a, V ⊆ S → H S = H₀ S) →
    ∀ (Ω : Type) [Fintype Ω] (α : Ω → E) (t : Ω → ℝ) (f : E → ℂ),
      relativeWeight R' R b a K H α t Q V f =
        retainedWeight R a H₀ α t V * f (relativeChange R' R b a K H₀ Q V)

def RelativeWeightStatement : Prop :=
  (∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → ∀ Q ∈ faces R a,
    chamberAbove R a Q ∈ parabolics R a ∧ Q ⊆ chamberAbove R a Q) ∧
  RelativeExpansionStatement.{e} ∧ RelativeTranslationStatement.{e} ∧ RelativeRestrictionStatement.{e}

end Langlands.Endoscopy.Weighted.ChamberWeight
