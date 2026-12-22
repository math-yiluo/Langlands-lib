import Langlands.Endoscopy.Weighted.FacetOrbitDepthModel
import Langlands.Endoscopy.Weighted.FacetWordIntegrality

/-! # The split depth bound for geometric conjugates of toral vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] affineBaseChange

/-- The chosen Chevalley model of the pinning of a chart built from words has root
matrices with entries of nonnegative valuation. -/
theorem integralModel : IntegralModelStatement.{i,x,y,r,u} := by
  intro D W k _ _ F _ _ _ _ A B P M w hM
  exact ⟨_, M.p.toSplitPinning.chevalleyGroup,
    fun a c c' => Chart.FromWords.ord_lieMat_raw hM _ a c c'⟩

/-- If a geometric conjugate of a toral vector of a chart normalized by words satisfies
the split depth bound, then every character value of the toral vector has valuation at
least the depth. -/
theorem orbitDepth : OrbitDepthStatement.{i,x,y,r,u} :=
  orbitDepth_of_integralModel integralModel

end Langlands.Endoscopy.Weighted.Facet
