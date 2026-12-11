import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement

/-! # Dimension of the Cartan root spaces -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]


/-- The root spaces of a θ-stable Cartan subalgebra are one-dimensional
(`CartanRootSpaceFinrankStatement R`), from `RealReductiveGroup.finrank_cartanRootSpace_eq_one`. -/
theorem cartanRootSpaceFinrank (R : RealReductiveGroup 𝔸 G) : CartanRootSpaceFinrankStatement R :=
  fun _ hh _ hα => R.finrank_cartanRootSpace_eq_one hh hα

end Langlands.RealReductive
