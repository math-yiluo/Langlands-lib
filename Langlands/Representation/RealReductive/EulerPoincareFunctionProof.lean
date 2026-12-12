import Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof
import Langlands.Representation.RealReductive.EulerPoincareFunctionReductionProof
import Langlands.Representation.RealReductive.TraceCasimirFormProof

/-!
# Euler–Poincaré functions from multipliers

The trace Casimir form and small Cartan tubes supply the two geometric inputs to
the Euler–Poincaré function construction.
-/

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The multiplier and Euler–Poincaré principles give Euler–Poincaré functions. -/
theorem eulerPoincareFunctionReduction (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    EulerPoincareFunctionReductionStatement.{u, v, w, w₂} R :=
  eulerPoincareFunctionCasimirForm R (traceCasimirForm_spec R) (cartanTubeNeighborhood R)

end Langlands.RealReductive
