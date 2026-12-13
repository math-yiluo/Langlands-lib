import Langlands.Representation.RealReductive.KFiniteMultiplierProof
import Langlands.Representation.RealReductive.LefschetzFunctionReductionProof
import Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleProof

namespace Langlands.RealReductive

set_option autoImplicit false
universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem lefschetzFunction (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    LefschetzFunctionStatement.{u, v, w, w₂} R :=
  lefschetzFunctionReduction R (kFiniteMultiplier R) (twistedEulerPoincarePrinciple R)

end Langlands.RealReductive
