import Langlands.Stabilization.Geometric.UnramifiedModelStatement
import Langlands.GroupScheme.IntegralModel.PinnedIntegralStability
import Langlands.GroupScheme.IntegralModel.PinnedConjugation

/-! # Reductive integral models by unramified descent -/

open Langlands.LocalGalois.Separable

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Conventions

/-- An unramified group admits a reductive integral model. -/
theorem unramifiedModel : UnramifiedModelStatement := by
  intro K _ _ _ _ G h
  let := h.1.isConnectedReductive.isAffineHom
  apply h.exists_reductive_model_of_pinned
  intro P
  obtain ⟨D⟩ := P.pinning.nonempty_integralRealization (fixedFieldIntegers K)
  exact D.hasStableUnramifiedModel (G := G) (P.compatibleAction D)

end Langlands.Stabilization.Conventions
