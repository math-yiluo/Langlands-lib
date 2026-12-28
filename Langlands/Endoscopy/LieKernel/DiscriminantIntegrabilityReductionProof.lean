import Langlands.Endoscopy.LieKernel.DiscriminantIntegrabilityReduction
import Langlands.Endoscopy.LieKernel.CartanLogIntegrability
import Langlands.Endoscopy.LieKernel.DiscriminantIntegrabilityAmbient

/-! # Reduction of both logarithmic discriminant estimates to the orbital bound -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- A normalized orbital bound on each Cartan suffices for logarithmic integrability
on the Lie algebra and on all its regular Cartans. -/
theorem discriminantIntegrabilityReduction : DiscriminantIntegrabilityReductionStatement.{u} := by
  intro hB F _ _ _ _ _ G _ _ hG n
  have hc := cartanLogIntegrable G hG n
  exact ⟨DiscriminantIntegrability.ambient n hc hB hG, hc⟩

end Langlands.Endoscopy.LieKernel
