import Langlands.Endoscopy.LocalDuality.WeylTwistRealizationReduction
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # Proof of the reduction of the realization of elliptic Weyl twists -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

/-- Normalizer cocycle lifting and realization imply the realization of elliptic Weyl twists. -/
theorem weylTwistRealizationReduction : WeylTwistRealizationReductionStatement.{u} := by
  intro hlift hreal F K _ _ _ _ _ _ _ G hG
  have hCG : IsConnectedReductive G := hG.isConnectedReductive
  obtain ⟨a⟩ := nonempty_choice F G hCG
  refine ⟨a, ?_⟩
  intro _ I P hP ρ hρ w hw hcoc hell
  have hsc : IsSimplyConnected a.cover := a.isCover.isSimplyConnectedCover.isSimplyConnected
  have hCred : IsConnectedReductive a.cover := hsc.isSemisimple.isConnectedReductive
  have hmax : IsMaximalTorus a.scInclusion := a.scInclusion_isMaximalTorus
  obtain ⟨n, hn, hncoc, hθ⟩ :=
    hlift F K a.cover hCred a.scTorus a.scInclusion hmax I P hP ρ hρ w hw hcoc hell
  choose θ hθN hθ using hθ
  obtain ⟨b, e, he⟩ := hreal F K G hCG a n θ hn hncoc hθN
  refine ⟨b, e, fun σ ν => ?_⟩
  have h := he σ⁻¹ ν
  rw [hθ σ⁻¹ ν, inv_inv] at h
  exact h

end Langlands.Endoscopy.LocalDuality
