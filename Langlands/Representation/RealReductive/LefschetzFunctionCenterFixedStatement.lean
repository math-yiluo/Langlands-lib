import Langlands.Representation.RealReductive.InvolutionInvariantCasimirFormStatement
import Langlands.Representation.RealReductive.LefschetzFunctionReductionStatement

/-! # Lefschetz functions when the compact adjoint action fixes the centre -/

namespace Langlands.RealReductive

open MeasureTheory

set_option autoImplicit false

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The multiplier reduction holds if the compact adjoint action fixes the enveloping centre
and the trace Casimir form exists with the involution invariance. -/
def LefschetzFunctionCenterFixedStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  (∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint (k : G) z = z) →
  InvolutionInvariantCasimirFormStatement R → LefschetzFunctionReductionStatement.{u, v, w, w₂} R

end Langlands.RealReductive
