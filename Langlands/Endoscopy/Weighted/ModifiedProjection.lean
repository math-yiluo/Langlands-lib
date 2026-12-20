import Langlands.Endoscopy.Weighted.SignedProjection
import Langlands.Endoscopy.Weighted.RootWeight

/-! # Projection and restriction of a modified chamber family -/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Type} [Fintype Ω]

/-- The restricted root vectors agree up to a specified nonnegative scale.
The same twisted root may occur with several indices. -/
def ProjectsRoots (R' R : Finset E) (b : Submodule ℝ E) (β α : Ω → E) (c : Ω → ℝ) : Prop :=
  ∀ i, β i ∈ R' ∧ α i ∈ R ∧ 0 ≤ c i ∧ restrictedRoot b (α i) = c i • restrictedRoot b (β i)

/-- The signed corrections preserve the projection identity, including a
simultaneous decomposition into two positive systems on both sides. -/
def ProjectModificationStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsLeviSpace R' b →
    IsRootSet R → IsLeviSpace R a → b ≤ a →
    ∀ (H' : Finset E → b) (H : Finset E → a), IsPositiveOrthogonalSet R' b (-H') →
    IsPositiveOrthogonalSet R a (-H) → HeightsUnder R' R b a H' H →
    ∀ (Ω : Type) [Fintype Ω] (β α : Ω → E) (c : Ω → ℝ), ProjectsRoots R' R b β α c →
    ∀ t : Ω → ℝ, SignedUnder R' R b a (modified b H' β (c * t)) (modified a H α t)

/-- The two faces are defined by the same point in the smaller space. -/
def RestrictProjectionStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsLeviSpace R' b →
    IsRootSet R → IsLeviSpace R a → b ≤ a →
    ∀ (H' : Finset E → b) (H : Finset E → a), SignedUnder R' R b a H' H →
    ∀ x ∈ b, let Q' := posSet R' x
             let Q := posSet R x
             SignedUnder (leviRoots R' Q') (leviRoots R Q) b a
               (fun S => H' (Q' ∪ S)) (fun S => H (Q ∪ S))

/-- Only roots of the Levi can contribute nonconstant changes on a face. -/
def retained (R Q : Finset E) (α : Ω → E) : Finset Ω :=
  Finset.univ.filter fun i => α i ∈ leviRoots R Q

/-- Outside roots give a common translation, invisible to the weight. -/
def RestrictModificationStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ H : Finset E → a, IsPositiveOrthogonalSet R a (-H) →
    ∀ (Ω : Type) [Fintype Ω] (α : Ω → E), (∀ i, α i ∈ R) → ∀ (t : Ω → ℝ) (Q : Finset E),
    Q ∈ faces R a →
      twistedWeight (leviRoots R Q) a (fun S => modified a H α t (Q ∪ S)) =
        twistedWeight (leviRoots R Q) a (modified a (fun S => H (Q ∪ S))
          (fun i : retained R Q α => α i.val) (fun i => t i.val))

def ModifiedProjectionStatement : Prop :=
  ProjectModificationStatement.{u} ∧ RestrictProjectionStatement.{u} ∧
    RestrictModificationStatement.{u}

end Langlands.Endoscopy.Weighted.ChamberWeight
