import Langlands.Endoscopy.Weighted.IntegralFixedCoset
import Langlands.Geometry.Building.TameDescent.FiniteFixedReductiveStatement

/-! # Reduction of `IntegralFixedStatement` to the field case and the coset assertion -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

universe u

/-- `IntegralFixedStatement` follows from the reductivity of neutral fixed groups of finite
actions of invertible order over fields and from the fixed-coset assertion for a given
reductive closed integral model of the neutral fixed group. -/
def IntegralFixedReductionStatement : Prop :=
  Langlands.Geometry.Building.FiniteFixedReductiveStatement.{u} →
    IntegralFixedCosetStatement.{u} → IntegralFixedStatement.{u}

end Langlands.Endoscopy.Weighted
