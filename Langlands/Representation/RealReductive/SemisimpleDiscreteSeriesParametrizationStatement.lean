import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement
import Mathlib.Algebra.Lie.Semisimple.Defs

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private parametrizationOnSlice from
  Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Harish-Chandra's parametrization on a compact Cartan of a connected linear semisimple
group with finite centre, using the shifted character lattice of that Cartan subgroup. -/
def SemisimpleDiscreteSeriesParametrizationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  LieAlgebra.HasTrivialRadical ℝ R.lieAlgebra →
  (Subgroup.center G : Set G).Finite →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup], parametrizationOnSlice.{u, v, w} R

end Langlands.RealReductive
