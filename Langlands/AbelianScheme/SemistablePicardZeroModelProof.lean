import Langlands.AbelianScheme.SemistablePicardZeroModelReduction
import Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupProof

/-! # The `Pic⁰` model theorem for semistable curves over a DVR -/

universe u

namespace Langlands.AbelianScheme

/-- **The `Pic⁰` model theorem for semistable curves** (Bosch, Lütkebohmert and Raynaud,
*Néron models*, §9.4, Theorem 1, after Deligne). For a semistable curve over a discrete
valuation ring there is a smooth, separated, quasi-compact commutative group scheme whose base
change to every field-valued point is the identity component of the Picard scheme of the
fibre. The reduction `semistablePicardZeroModelReduction` derives this from the open-subgroup
form `semistablePicardZeroOpenSubgroup`. -/
theorem semistablePicardZeroModel : SemistablePicardZeroModelStatement.{u} :=
  semistablePicardZeroModelReduction semistablePicardZeroOpenSubgroup

end Langlands.AbelianScheme
