import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement

/-! # Passage from finite groups to p-divisible groups -/

universe u

namespace Langlands

/-- The finite anti-equivalence and its comparisons suffice for the integral
tower anti-equivalence with all three comparisons. -/
def PDivisibleDieudonneTangentOfFiniteStatement : Prop :=
  FiniteDieudonneStatement.{u} → PDivisibleDieudonneTangentStatement.{u}

end Langlands
