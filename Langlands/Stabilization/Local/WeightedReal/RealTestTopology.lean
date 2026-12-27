import Langlands.Stabilization.Local.WeightedReal.PaleyWienerLift
import Langlands.Endoscopy.GeometricTransfer.ArchTest

/-! # Chart and Lie derivative topologies in MW V.1.2 -/

open Langlands.Analysis Langlands.Endoscopy.GeometricTransfer TopologicalSpace
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- On the real Lie group chart, extension by zero from coordinate charts gives
the same topology as the compact stages defined using words in Lie derivatives.
Each such stage has the subspace topology on the fixed-support tests. -/
def RealTestTopologyStatement : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let S := ArchTest.source 𝓘(ℝ, E) G
    testTopology E G = S.topology ∧
    ∀ K : Compacts G, testsOn E (K : Set G) = S.stage K ∧
      S.stageTopology K = induced (S.stage K).subtype (testTopology E G)

#check RealTestTopologyStatement

end Langlands.Stabilization.Local.WeightedReal
