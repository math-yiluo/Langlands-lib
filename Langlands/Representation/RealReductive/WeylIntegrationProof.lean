import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.Representation.RealReductive.CartanWeylIntegral

/-! # The Weyl integration formula on the zero group -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The Weyl integration formula for connected real points, with absolute convergence of the
orbital integrals in the sense of `WeylIntegrationStatement`. -/
theorem weylIntegrationStatement : WeylIntegrationStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R hR r h hθ hd hc μ _ μH _ _ ν hν f hf
  obtain ⟨_, _, ⟨_, hregular, _⟩, _⟩ := cartanSubgroupStatement.{u, v} A G R hR
  exact weylIntegration_of_ae_isRegular R hR h hθ hd hc μ μH ν hν f hf (hregular μ inferInstance)

end Langlands.RealReductive
