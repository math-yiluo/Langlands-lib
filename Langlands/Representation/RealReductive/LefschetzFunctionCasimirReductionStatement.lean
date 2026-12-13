import Langlands.Representation.RealReductive.CasimirDensityRegularizationStatement
import Langlands.Representation.RealReductive.LefschetzFunctionReductionStatement

/-! # Lefschetz functions assuming regularization on scalar Casimir modules -/

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Regularization acting on scalar Casimir modules suffices for the Lefschetz reduction,
including when the compact adjoint action permutes infinitesimal characters. -/
def LefschetzFunctionCasimirReductionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  CasimirDensityRegularizationStatement.{u, v, w} R → LefschetzFunctionReductionStatement.{u, v, w, w₂} R

end Langlands.RealReductive
