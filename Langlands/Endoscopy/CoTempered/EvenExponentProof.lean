import Langlands.Endoscopy.CoTempered.EvenExponentStatement
import Langlands.Endoscopy.CoTempered.ComponentTransferProof

/-! # Jacquet exponent implications for full even orthogonal parabolics -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even.FullSystem
open CoTempered
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v

/-- Apply the connected chart comparison separately for the two parabolic families. -/
theorem exponent : ExponentStatement.{u,v} := by
  intro p hp F m d D T hT
  exact ⟨fun R => componentTransfer.{u,v} (system m d) D R T hT,
    fun R => componentTransfer.{u,v} (allSystem m d) D R T hT⟩

end Langlands.Endoscopy.ClassicalTits.Even.FullSystem
