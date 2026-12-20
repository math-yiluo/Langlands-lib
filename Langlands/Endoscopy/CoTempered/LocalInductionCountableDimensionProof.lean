import Langlands.Endoscopy.CoTempered.LocalInductionCountableDimensionStatement
import Langlands.Representation.Smooth.AdmissibleCountableDimensionProof

/-! # Proof of countable dimension of the induced representations of a local packet table -/

namespace Langlands.Endoscopy.CoTempered

universe u v w i g r o a

/-- The carrier of `R.ind p c` has at most countable dimension when `(B.group x).X` is
first countable, because the induction is admissible. -/
theorem localInductionCountableDimension :
    LocalInductionCountableDimensionStatement.{u, v, w, i, g, r, o, a} := by
  intro W _ _ K B D R x p c _
  exact Langlands.admissibleCountableDimension (R.ind p c) (R.adm p c)

end Langlands.Endoscopy.CoTempered
