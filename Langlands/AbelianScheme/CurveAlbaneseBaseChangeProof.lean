import Langlands.AbelianScheme.CurveAlbaneseBaseChangeOfWeilRestriction
import Langlands.AbelianScheme.FiniteSeparableWeilRestrictionProof

/-! # Proof that the Albanese property of a curve is stable under finite separable base change

`Langlands.AbelianScheme.CurveAlbaneseBaseChangeStatement` follows from the existence of Weil
restrictions of abelian schemes along finite separable field extensions
(`Langlands.AbelianScheme.finiteSeparableWeilRestriction`) and the reduction
`Langlands.AbelianScheme.CurveAlbaneseWeilRestriction.curveAlbaneseBaseChange_of_weilRestriction`.
-/

universe u

namespace Langlands.AbelianScheme

/-- The Albanese property of a smooth proper curve over a field is preserved by finite separable
extension of the base field. -/
theorem curveAlbaneseBaseChange : CurveAlbaneseBaseChangeStatement.{u} :=
  CurveAlbaneseWeilRestriction.curveAlbaneseBaseChange_of_weilRestriction
    finiteSeparableWeilRestriction

end Langlands.AbelianScheme
