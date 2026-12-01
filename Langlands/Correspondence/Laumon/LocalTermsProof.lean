import Langlands.Correspondence.Laumon.LocalTermsReduction
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence
import Langlands.Correspondence.Laumon.CompletionSwanIndependence
import Langlands.Correspondence.Laumon.UnramifiedCompletionSwan

/-!
# Well-defined local terms on curves

The local terms of Laumon 1987, (2.2.1), are well defined (`LocalTermsStatement`): the four
local inputs of `LocalTermsReduction` hold.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Well-defined local terms for constructible complexes on curves** (Laumon 1987, (2.2.1)). -/
theorem localTermsStatement : LocalTermsStatement.{u} :=
  localTermsStatement_of_inputs lisseStalkDimension pointCompletionChoiceExistence
    completionSwanIndependence unramifiedCompletionSwan

end Langlands.Henniart.Laumon
