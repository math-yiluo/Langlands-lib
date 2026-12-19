import Langlands.Correspondence.FullCorrespondenceReduction
import Langlands.Correspondence.SupercuspidalCorrespondenceProof

/-!
# The full local Langlands correspondence for GL_n

Over every p-adic field there is exactly one full correspondence: the reduction
`fullCorrespondenceStatement_of_supercuspidalCorrespondence` applied to the
proved `SupercuspidalCorrespondenceStatement`.
-/

noncomputable section

namespace Langlands.Correspondence

universe uF uP uA

/-- For every prime `p` and every p-adic field `F` there is exactly one full
local Langlands correspondence for `GL_n(F)`, all `n ≥ 1`, with independent
field, parameter-carrier and representation-carrier universes. -/
theorem fullCorrespondenceStatement : FullCorrespondenceStatement.{uF, uP, uA} :=
  fullCorrespondenceStatement_of_supercuspidalCorrespondence
    supercuspidalCorrespondence.{uF, uP, uA}

end Langlands.Correspondence
