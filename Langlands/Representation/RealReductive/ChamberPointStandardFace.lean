import Langlands.Representation.RealReductive.ChamberPointParabolic
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement

/-! # The standard face determined by a chamber point -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)


/-- The parabolic of a closed chamber point is a standard face. -/
theorem chamberPointStandardFace (hMin : P₀.IsMinimal) {H : P₀.splitPart}
    (hH : H ∈ P₀.closedPositiveChamber) :
    P₀.StandardFace (P₀.chamberPointParabolic hMin H) :=
  ⟨P₀.chamberPointParabolic_splitPart_le hMin H, hH⟩

end Langlands.RealReductive.ParabolicPair
