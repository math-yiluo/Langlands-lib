import Langlands.Endoscopy.Weighted.DiagramMatchingTransportReduction
import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof
import Langlands.Endoscopy.Weighted.DiagramWeylRealizationProof

/-! # Compatible Galois transport for a matching pair: proof -/

namespace Langlands.Endoscopy.Weighted

universe v

/-- The transporters of a regular geometric pair have compatible transport
through the simply connected cover of the neutral fixed group. -/
theorem diagramMatchingTransport : DiagramMatchingTransportStatement.{v} :=
  diagramMatchingTransport_of_inputs diagramRegularWeyl.{0, v} diagramWeylRealization

end Langlands.Endoscopy.Weighted
