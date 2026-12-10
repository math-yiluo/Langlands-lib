import Langlands.Representation.NormalizedIntertwining.NonzeroLongestIntertwinerImage
import Langlands.Representation.NormalizedIntertwining.QuotientImageCore
import Langlands.Representation.NormalizedIntertwining.QuotientImageRankZero

/-!
# Proof of the image theorem for nonzero intertwiners to the reversed induction

In positive rank, grouping equal real exponents identifies the two inductions
with upper and opposite inductions of the same regular Langlands datum.
In rank zero the source is one-dimensional.
-/

namespace Langlands.NormalizedIntertwining

open GeneralLinear QuotientImage

universe uF uV

/-- Every nonzero intertwiner to the reversed induction realizes the irreducible
head of the ordered induction. -/
theorem nonzeroLongestIntertwinerImage : NonzeroLongestIntertwinerImageStatement.{uF, uV} := by
  intro p _ F T N B δ hδ s hs A hA
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hB : B.length = 0 := Nat.le_zero.mp (hN ▸ B.length_le)
    exact isIrreducibleHead_range_of_length_eq_zero.{uF, max uF uV} T hB δ s _ _ A hA
  · exact isIrreducibleHead_range.{uF, uV} T hN δ hδ s hs A hA

end Langlands.NormalizedIntertwining
