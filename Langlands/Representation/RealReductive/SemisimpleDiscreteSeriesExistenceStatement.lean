import Langlands.Representation.RealReductive.DiscreteSeriesExistenceStatement
import Mathlib.Algebra.Lie.Semisimple.Defs

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Harish-Chandra's compact Cartan criterion for a connected linear semisimple group
with finite centre, stated for square integrability of all Hilbert matrix coefficients. -/
def SemisimpleDiscreteSeriesExistenceStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  LieAlgebra.HasTrivialRadical ℝ R.lieAlgebra →
  (Subgroup.center G : Set G).Finite →
  ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure →
    ((∃ π : HilbertRepresentation.{v, w} G, π.IsIrreducible ∧ π.IsUnitary ∧
      ∀ x y, MemLp (fun g : G => ⟪x, π.action g y⟫_ℂ) 2 μ) ↔ R.HasCompactCartan)

end Langlands.RealReductive
