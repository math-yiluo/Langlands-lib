import Langlands.Geometry.FormalGroup.FiniteDieudonneProof
import Langlands.Geometry.FormalGroup.DieudonneTangentOfFinite

/-! # Integral Dieudonné theory with the cotangent comparison -/

universe u
namespace Langlands

/-- The compatible finite realization yields the integral one with cotangent comparison. -/
theorem pDivisibleDieudonneTangent : PDivisibleDieudonneTangentStatement.{u} :=
  pDivisibleDieudonneTangentOfFinite finiteDieudonne

end Langlands
