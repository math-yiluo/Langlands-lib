import Langlands.Endoscopy.Weighted.FaceExpansion
import Langlands.Endoscopy.Weighted.ModifiedProjection

/-! # Centralizer descent with a change of heights in the twisted space -/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E} {Ω : Type} [Fintype Ω]

/-- A point in each twisted face and a transverse offset for descent in the
corresponding centralizer Levi. -/
structure FaceSections (R' R : Finset E) (b a : Submodule ℝ E) where
  x : Finset E → E
  ξ : Finset E → E
  represents : ∀ Q ∈ faces R' b, x Q ∈ b ∧ posSet R' (x Q) = Q
  centers : ∀ Q ∈ faces R' b,
    centralSpace (leviRoots R' Q) ≤ centralSpace (leviRoots R (posSet R (x Q)))
  transverse : ∀ Q ∈ faces R' b, IsTransverseOffset (leviRoots R (posSet R (x Q))) b a (ξ Q)

namespace FaceSections
variable (D : FaceSections R' R b a)

/-- Levi spaces with nonzero descent coefficient inside the centralizer face. -/
def support (Q : Finset E) : Finset (Submodule ℝ E) :=
  (leviSpaces (leviRoots R (posSet R (D.x Q))) a).filter fun L =>
    dDescent b (centralSpace (leviRoots R' Q)) a L ≠ 0

/-- Combine the centralizer face at `x Q` with the selected face of its Levi. -/
def selected (Q : Finset E) (L : Submodule ℝ E) : Finset E :=
  let B := posSet R (D.x Q)
  B ∪ descentSection (leviRoots R B) b (centralSpace (leviRoots R' Q)) (D.ξ Q) L

end FaceSections

/-- Modify only by the root indices in the given Levi. -/
def retainedWeight (R : Finset E) (a : Submodule ℝ E) (H : Finset E → a)
    (α : Ω → E) (t : Ω → ℝ) (B : Finset E) : ℂ :=
  twistedWeight (leviRoots R B) a (modified a (fun S => H (B ∪ S))
    (fun i : retained R B α => α i.val) (fun i => t i.val))

/-- Existence under compatibility of the restricted root directions, and
identification of the final face space on the support of descent. -/
def FaceSectionsStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsLeviSpace R' b →
    IsRootSet R → IsLeviSpace R a → b ≤ a →
    ((∀ α ∈ R, restrictedRoot b α ≠ 0 →
        ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β) →
      Nonempty (FaceSections R' R b a)) ∧
    ∀ D : FaceSections R' R b a, ∀ Q ∈ faces R' b, ∀ L ∈ D.support Q,
      D.selected Q L ∈ faces R a ∧ faceSpace R a (D.selected Q L) = L

/-- The changed height `K` occurs on the right only through the projections
of `K - H'`. The inner weights use the original centralizer height `H`. -/
def DescendModificationStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R' R : Finset E) (b a : Submodule ℝ E), IsRootSet R' → IsLeviSpace R' b →
    IsRootSet R → IsLeviSpace R a → b ≤ a →
    ∀ (D : FaceSections R' R b a) (f : Finset E → E → ℂ), SeparateHeights R' b f →
    ∀ (K H' : Finset E → b) (H : Finset E → a), IsPositiveOrthogonalSet R' b (-K) →
    IsPositiveOrthogonalSet R' b (-H') → IsPositiveOrthogonalSet R a (-H) →
    HeightsUnder R' R b a H' H → ∀ k, ProjectsOnFaces R' b (K - H') k →
    ∀ (Ω : Type) [Fintype Ω] (β α : Ω → E) (c : Ω → ℝ), ProjectsRoots R' R b β α c →
    ∀ t : Ω → ℝ, twistedWeight R' b (modified b K β (c * t)) =
      ∑ Q ∈ faces R' b, f Q (k Q) * ∑ L ∈ D.support Q,
        (dDescent b (centralSpace (leviRoots R' Q)) a L : ℂ) *
          retainedWeight R a H α t (D.selected Q L)

def FaceDescentStatement : Prop := FaceSectionsStatement.{u} ∧ DescendModificationStatement.{u}

end Langlands.Endoscopy.Weighted.ChamberWeight
