import Langlands.Geometry.FormalGroup.DieudonneTangentOfFiniteStatement
import Langlands.Geometry.FormalGroup.DieudonneTowerCotangent
import Langlands.Geometry.FormalGroup.DieudonneTowerBaseChange
import Langlands.Geometry.FormalGroup.DieudonneTowerDual

/-! # The compatible tower anti-equivalence from the finite one -/

universe u

namespace Langlands

/-- The same finite family supplies the integral functor and its comparisons. -/
theorem pDivisibleDieudonneTangentOfFinite : PDivisibleDieudonneTangentOfFiniteStatement.{u} := by
  intro h p hp
  obtain ⟨D, _, hd, hb, hc⟩ := h p
  refine ⟨fun k _ _ _ => (D k).integral, ?_, ?_, ?_⟩
  · intro k _ _ _
    exact (D k).integral_dual (hd k)
  · intro k K _ _ _ _ _ _ _
    exact (D k).integral_baseChange (D K) (hb k K)
  · intro k _ _ _
    exact (D k).integral_cotangent (hc k).1 (hc k).2

end Langlands
