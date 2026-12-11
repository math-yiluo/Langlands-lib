import Langlands.Representation.RealReductive.Representation
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Equivariant sections for compact restrictions of Hilbert representations -/

namespace Langlands.RealReductive

open MeasureTheory

set_option autoImplicit false

universe v w w'

/-- Averaging a bounded section over `K` makes it `K`-equivariant. For an admissible source,
the quotient is then admissible for `K` as well. -/
def CompactEquivariantSectionStatement : Prop :=
  ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : HilbertRepresentation.{v, w} G) (Q : HilbertRepresentation.{v, w'} G)
    (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
    ∀ (p : V.Space →L[ℂ] Q.Space) (s : Q.Space →L[ℂ] V.Space),
      (∀ y, p (s y) = y) →
      (∀ (k : K) (x : V.Space), p (V.action (k : G) x) = Q.action (k : G) (p x)) →
      ∃ t : Q.Space →ₗ[ℂ] V.Space, (∀ y, p (t y) = y) ∧
        (∀ (k : K) (y : Q.Space), t (Q.action (k : G) y) = V.action (k : G) (t y)) ∧
        (IsAdmissibleLC V.action K → IsAdmissibleLC Q.action K)

end Langlands.RealReductive
