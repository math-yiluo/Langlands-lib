import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof

/-! # Harish-Chandra finiteness on the adelic parabolic quotient -/

universe u

namespace Langlands.Automorphic.GroupSchemeFunctions

/-- A fixed finite level, cofinite central ideal and finite-dimensional compact profile space
give a finite-dimensional span of automorphic functions on the parabolic quotient. -/
theorem parabolicHarishChandraFiniteness : ParabolicHarishChandraFinitenessStatement.{u} :=
  parabolicHarishChandraFiniteness_of_arithmetic_and_center.{u}
    (arithmeticHarishChandraFiniteness_of_leviCenterRestriction.{u}
      parabolicLeviCenterRestriction.{u})
    parabolicLeviCenterRestriction.{u}

end Langlands.Automorphic.GroupSchemeFunctions
