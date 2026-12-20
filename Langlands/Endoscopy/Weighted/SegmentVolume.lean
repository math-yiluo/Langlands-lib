import Langlands.Endoscopy.Weighted.WeightHull

/-! # Projected Arthur volumes after adjoining segments -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type v} {Ω : Type}

/-- Endpoints of one segment over every member of the old list. -/
def ends (Y : I → E) (x : E) (t : ℝ) : I × Bool → E :=
  fun i => if i.2 then Y i.1 + t • x else Y i.1

/-- All choices of endpoints, before taking the convex hull. -/
def corners (Y : I → E) (x : Ω → E) (t : Ω → ℝ) (A : Finset Ω) : I × Finset Ω → E :=
  fun i => Y i.1 + ∑ j ∈ A ∩ i.2, t j • x j

/-- Volume gained along one segment. The direction need not lie in the
projection space. -/
def OneSegmentStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (I : Type v) [Finite I] (Y : I → E) (x : E) (t : ℝ), 0 ≤ t →
    projectedWeight V (ends Y x t) = projectedWeight V Y +
      t * ‖V.starProjection x‖ * projectedWeight (V ⊓ (ℝ ∙ x)ᗮ) Y

/-- The summand for a selected list of directions. Linear dependence is
accounted for by the vanishing of the Gram volume. -/
def piece [FiniteDimensional ℝ E] [Finite I] (V : Submodule ℝ E) (Y : I → E)
    (x : Ω → E) (t : Ω → ℝ) (s : Finset Ω) : ℝ :=
  gramVolume (fun j : s => V.starProjection (x j)) * (∏ j ∈ s, t j) *
    projectedWeight (V ⊓ (Submodule.span ℝ (x '' (s : Set Ω)))ᗮ) Y

/-- Simultaneous addition of nonnegative segments. -/
def SegmentsStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (I : Type v) [Finite I] (Y : I → E) (Ω : Type) [Fintype Ω]
    (x : Ω → E) (t : Ω → ℝ) (A : Finset Ω), (∀ i ∈ A, 0 ≤ t i) →
    projectedWeight V (corners Y x t A) = ∑ s ∈ A.powerset, piece V Y x t s

def SegmentVolumeStatement : Prop := OneSegmentStatement.{u,v} ∧ SegmentsStatement.{u,v}

end Langlands.Endoscopy.Weighted.ChamberWeight
