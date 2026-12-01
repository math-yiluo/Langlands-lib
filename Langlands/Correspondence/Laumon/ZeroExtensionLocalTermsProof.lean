import Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsReduction
import Langlands.Correspondence.Laumon.LocalTermsReduction
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence
import Langlands.Correspondence.Laumon.CompletionSwanIndependence
import Langlands.Correspondence.Laumon.UnramifiedCompletionSwan

/-!
# Local terms and compact support of an extension by zero

Laumon (1987), (2.2.1), p. 155, and the boundary terms of Théorème (2.2.1.2), p. 156. This module
proves `ZeroExtensionLocalTermsStatement` (`zeroExtensionLocalTerms`): for a lisse sheaf `F` on
a nonempty open `U` of a smooth curve `X` over a finite field, with `j : U → X` the inclusion,
`r(j_!F) = rank F`; at a point `z ∈ U` with finite residue field `r_z(j_!F) = rank F` and
`s_z(j_!F) = a_z(j_!F) = 0`; at such a point `z ∉ U`, `r_z(j_!F) = 0`, `s_z(j_!F) = sw_z(F)` and
`a_z(j_!F) = rank F + sw_z(F)`; and `χ_c(X, j_!F) = χ_c(U, F)`.

The proof composes results of the Library:

* `zeroExtensionLocalTermsReduction`
  (`Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsReduction`): `LocalTermsStatement`
  implies `ZeroExtensionLocalTermsStatement`;
* `localTermsStatement_of_inputs` (`Langlands.Correspondence.Laumon.LocalTermsReduction`):
  `LocalTermsStatement` follows from `LisseStalkDimensionStatement`,
  `PointCompletionChoiceExistenceStatement`, `CompletionSwanIndependenceStatement` and
  `UnramifiedCompletionSwanStatement`;
* `lisseStalkDimension`, `pointCompletionChoiceExistence`, `completionSwanIndependence` and
  `unramifiedCompletionSwan`, which prove these four statements.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Local terms and compact support of an extension by zero** (Laumon (2.2.1), p. 155; the
boundary terms of Théorème (2.2.1.2), p. 156): proof of `ZeroExtensionLocalTermsStatement`. The
well-definedness of the local terms (`LocalTermsStatement`), obtained from its four local inputs
by `localTermsStatement_of_inputs`, gives the local terms of `j_!F` by
`zeroExtensionLocalTermsReduction`. -/
theorem zeroExtensionLocalTerms : ZeroExtensionLocalTermsStatement.{u} :=
  zeroExtensionLocalTermsReduction
    (localTermsStatement_of_inputs lisseStalkDimension pointCompletionChoiceExistence
      completionSwanIndependence unramifiedCompletionSwan)

end Langlands.Henniart.Laumon
