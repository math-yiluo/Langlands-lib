import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionCompletionSwanTransportProof
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence

/-!
# Independence of the torsion Swan conductor from the completion choice

This module proves `Langlands.Henniart.Laumon.TorsionCompletionSwanIndependenceStatement`
(module `Langlands.Correspondence.Laumon.TorsionEulerPoincareInputs`): at every closed point of
a smooth curve over a finite field there is a completion choice, and the torsion Swan conductor
`torsionCompletionSwan` does not depend on the choice.

It combines `torsionCompletionSwanIndependenceStatement_of_existence_of_transport` with its two
inputs: `pointCompletionChoiceExistence` (existence of completion choices) and
`torsionCompletionSwanTransport` (transport of the conductor between two places above the
point).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- At every closed point of a smooth curve over a finite field there is a completion choice,
and the torsion Swan conductor of an étale sheaf on a nonempty open does not depend on the
completion choice. -/
theorem torsionCompletionSwanIndependence : TorsionCompletionSwanIndependenceStatement.{u} :=
  torsionCompletionSwanIndependenceStatement_of_existence_of_transport
    pointCompletionChoiceExistence torsionCompletionSwanTransport

end Langlands.Henniart.Laumon
