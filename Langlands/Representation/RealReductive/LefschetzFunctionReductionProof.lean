import Langlands.Representation.RealReductive.LefschetzFunctionCasimirReductionProof
import Langlands.Representation.RealReductive.CasimirDensityRegularizationProof

namespace Langlands.RealReductive

set_option autoImplicit false
universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem lefschetzFunctionReduction (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    LefschetzFunctionReductionStatement.{u,v,w,w₂} R :=
  lefschetzFunctionCasimirReduction R (casimirDensityRegularization R)

end Langlands.RealReductive
