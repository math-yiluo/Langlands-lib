import Langlands.Endoscopy.Weighted.ChamberWeight
import Langlands.Endoscopy.Weighted.SegmentVolume

/-! # Signed shifts by restricted roots in a chamber family -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Type} [Fintype Ω]

/-- Root vectors projected to the original Levi space. -/
def directions (a : Submodule ℝ E) (α : Ω → E) : Ω → E :=
  fun i => (restrictedRoot a (α i) : E)

/-- The vertices for the original negative heights. -/
def points (R : Finset E) (a : Submodule ℝ E) (H : Finset E → a) : parabolics R a → E :=
  fun P => ((-H P.val : a) : E)

/-- Select the upper endpoint of the segment when the root is positive. -/
def moved (a : Submodule ℝ E) (H : Finset E → a) (α : Ω → E) (t : Ω → ℝ)
    (P : Finset E) : a :=
  H P - ∑ i, if α i ∈ P then t i • restrictedRoot a (α i) else 0

/-- The symmetric convention uses the positive member of each pair of
opposite roots and the parameter divided by two. -/
def modified (a : Submodule ℝ E) (H : Finset E → a) (α : Ω → E) (t : Ω → ℝ)
    (P : Finset E) : a :=
  H P - ∑ i, (t i / 2) • restrictedRoot a (if α i ∈ P then α i else -α i)

/-- The new family need not be positive. For nonnegative parameters the
one-sided shift does preserve positivity and adds all the segments to the hull. -/
def RootHullStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (H : Finset E → a), IsPositiveOrthogonalSet R a (-H) →
    ∀ (Ω : Type) [Fintype Ω] (α : Ω → E), (∀ i, α i ∈ R) → ∀ t : Ω → ℝ,
    IsFamily R a (heightFamily a (modified a H α t)) ∧
    ((∀ i, 0 ≤ t i) → IsPositiveOrthogonalSet R a (-(moved a H α t)) ∧
      projectedWeight (relativeSpace R a) (points R a (moved a H α t)) =
        projectedWeight (relativeSpace R a)
          (corners (points R a H) (directions a α) t Finset.univ))

/-- The segment expansion is polynomial in the parameters even when a
modified family has lost positivity. -/
def SignedSegmentsStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (H : Finset E → a), IsPositiveOrthogonalSet R a (-H) →
    ∀ (Ω : Type) [Fintype Ω] (α : Ω → E), (∀ i, α i ∈ R) → ∀ t : Ω → ℝ,
    twistedWeight R a (modified a H α t) =
      ∑ s : Finset Ω, (piece (relativeSpace R a) (points R a H) (directions a α) t s : ℂ)

def RootWeightStatement : Prop := RootHullStatement.{u} ∧ SignedSegmentsStatement.{u}

end Langlands.Endoscopy.Weighted.ChamberWeight
