import Langlands.Endoscopy.Weighted.WeightVariation

/-! # Separation of an additive change of chamber heights by faces -/

noncomputable section
open Classical Module

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projected value of a height is common to all chambers above a face. -/
def ProjectsOnFaces (R : Finset E) (a : Submodule ℝ E) (K : Finset E → a)
    (k : Finset E → E) : Prop :=
  ∀ Q ∈ faces R a, ∀ P ∈ parabolics R a, Q ⊆ P →
    k Q = (faceSpace R a Q).starProjection (K P : E)

/-- Existence of the projected values for differences of heights. -/
def FaceValuesStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ K, SignedHeight R a K → ∃ k, ProjectsOnFaces R a K k

/-- The dimension of the face modulo the center. -/
def faceDegree (R : Finset E) (a : Submodule ℝ E) (Q : Finset E) : ℕ :=
  finrank ℝ (relativeSpace R a) - finrank ℝ (relativeSpace (leviRoots R Q) a)

/-- Each coefficient uses only the projected change at its own face.
The same continuous functions work for every pair of signed heights. -/
def SeparateHeights (R : Finset E) (a : Submodule ℝ E) (c : Finset E → E → ℂ) : Prop :=
  (∀ Q, Continuous (c Q)) ∧ c ∅ = (fun _ => 1) ∧
  ∀ H K, SignedHeight R a H → SignedHeight R a K → ∀ k, ProjectsOnFaces R a K k →
    ∀ t : ℝ, twistedWeight R a (H + t • K) =
      ∑ Q ∈ faces R a, (t : ℂ) ^ faceDegree R a Q * c Q (k Q) * onFace R a H Q

def FaceExpansionStatement : Prop :=
  FaceValuesStatement.{u} ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
      ∃ c, SeparateHeights R a c

end Langlands.Endoscopy.Weighted.ChamberWeight
