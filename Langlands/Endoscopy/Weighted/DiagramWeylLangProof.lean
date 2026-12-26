import Langlands.Endoscopy.Weighted.DiagramWeylLangReduction
import Langlands.Endoscopy.Weighted.DiagramWeylPeriodicProof
import Langlands.Endoscopy.Weighted.DiagramIntegralTransportProof

/-! # Realizing a Weyl action by an integral Frobenius coboundary: proof -/

namespace Langlands.Endoscopy.Weighted

universe u

/-- A prescribed geometric Weyl action has a representative of the form `g * (σ • g)⁻¹` with `g`
integral over a finite unramified extension: integral transporters for the tori, periodic
integral representatives of the Weyl action, and the Lang equation for `diagramFrobenius`. -/
theorem diagramWeylLang : DiagramWeylLangStatement.{u} :=
  diagramWeylLang_of_periodic diagramIntegralTransport diagramWeylPeriodic

end Langlands.Endoscopy.Weighted
