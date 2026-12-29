import Langlands.Endoscopy.LieTrace.OrdinaryBounds
import Langlands.Endoscopy.Generic.OrdinaryFibresProof

/-! # Finite rational transversals for diagram fibres -/

namespace Langlands.Endoscopy.LieTrace
universe u

theorem diagramFibres : DiagramFibresStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ C _ _ _
  exact ⟨fun y _ => Generic.OrdinaryFibres.forward C y _ fun _ h => h,
    fun x _ => Generic.OrdinaryFibres.reverse C x _ fun _ h => h⟩

end Langlands.Endoscopy.LieTrace
