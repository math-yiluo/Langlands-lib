import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeStatement
import Mathlib.Algebra.Lie.Semisimple.Defs

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private hasLowestKType from
  Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeStatement

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The two clauses of the lowest `K`-type theorem for a connected linear semisimple group
with finite centre. The parameter is regular in the shifted character lattice of the chosen
compact Cartan. Schmid (1975), Theorems (1.3)–(1.4), and Borel–Wallach (2000), II.5.2. -/
def SemisimpleDiscreteSeriesLowestKTypeStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  LieAlgebra.HasTrivialRadical ℝ R.lieAlgebra →
  (Subgroup.center G : Set G).Finite →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ)
    (π : HilbertRepresentation.{v, w} G),
    R.IsDiscreteSeriesOfParameter 𝔱 lam μ π → hasLowestKType R 𝔱 lam π

end Langlands.RealReductive
