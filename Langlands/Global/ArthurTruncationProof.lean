import Langlands.Global.ArthurTruncationFinitenessProof
import Langlands.Global.ArthurTruncationSelfAdjointProof
import Langlands.Global.ArthurTruncationProjectionProof
import Langlands.Global.ArthurTruncationCancellationProof

/-! # Arthur's pointwise truncation theorem -/

universe u

namespace Langlands.Global.ArthurTruncation

/-- The finiteness, pairing, pointwise projection and cancellation assertions for Arthur's
truncation (Arthur 2005, §13, p. 68 and Propositions 13.1 and 13.3). -/
theorem arthurTruncation : ArthurTruncationStatement.{u} :=
  ⟨truncationFiniteness.{u}, truncationSelfAdjoint.{u}, truncationProjection.{u},
    truncationCancellation.{u}⟩

end Langlands.Global.ArthurTruncation
