import Langlands.Endoscopy.Weighted.FacetInclusionTorusActionProof

/-! # Correcting an enclosing action inside the smaller grade kernel -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 140000

/-- Lift the common torus representative to the smaller compact, then
evaluate the equality of permutations at the required depth. -/
theorem inclusionCentralizer : InclusionCentralizerStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S k _ _ F _ _ _ _ A B P V _ _ _ e W t t₀ v₀ v d N
    hp hr he h₀ hv he₀ h₀₀ hv₀ Y Y₀ Z Z₀ U U₀ i y hy
  obtain ⟨b, hb, heq⟩ := inclusionTorusAction hp hr he h₀ hv he₀ h₀₀ hv₀ i y hy
  obtain ⟨x, hx, _, he'⟩ := i.exists_gradePerm_lift_of_onTorus y hy b hb heq
  exact ⟨x, hx, congrFun he' d⟩

end Langlands.Endoscopy.Weighted.Facet
