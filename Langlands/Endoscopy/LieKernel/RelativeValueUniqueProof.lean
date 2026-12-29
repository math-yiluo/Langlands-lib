import Langlands.Endoscopy.LieKernel.RelativeValueUnique
import Langlands.Endoscopy.LieKernel.RelativeFixedDiagram
import Langlands.Endoscopy.LieKernel.RelativeValueTransport

namespace Langlands.Endoscopy.LieKernel

open LieTrace.OrdinaryContext

universe u

/-- Changing either diagram or any auxiliary choice preserves the relative Lie factor. -/
theorem relativeValueUnique : RelativeValueUniqueStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ _ hS _ C hRoots
    y x y' x' d e d' e' v w hv hw
  exact RelativeValue.eq_of_same_diagrams hRoots (RelativeValue.transport hS hRoots e e' hv) hw

end Langlands.Endoscopy.LieKernel
