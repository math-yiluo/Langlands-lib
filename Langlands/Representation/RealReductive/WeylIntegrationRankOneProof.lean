import Langlands.Representation.RealReductive.CartanSubgroupRankOneProof
import Langlands.Representation.RealReductive.CartanWeylIntegral
import Langlands.Representation.RealReductive.WeylIntegrationRankOneStatement

/-! # The Weyl integration formula in split rank at most one -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

theorem weylIntegrationRankOneStatement : WeylIntegrationRankOneStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R hR hrank r h hθ hd hc μ _ μH _ _ ν hν f hf
  obtain ⟨_, _, ⟨_, hregular, _⟩, _⟩ := cartanSubgroupRankOneStatement.{u, v} A G R hR hrank
  exact weylIntegration_of_ae_isRegular R hR h hθ hd hc μ μH ν hν f hf (hregular μ inferInstance)

end Langlands.RealReductive
