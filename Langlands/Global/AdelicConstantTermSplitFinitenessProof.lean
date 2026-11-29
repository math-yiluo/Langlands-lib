import Langlands.Global.AdelicConstantTermSplitFinitenessReduction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof

/-! # Finiteness of constant terms under the positive split component -/

universe u

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- Left translates of the constant term by the positive split component span a
finite-dimensional complex vector space. -/
theorem constantTermSplitComponentFiniteness :
    ConstantTermSplitComponentFinitenessStatement.{u} :=
  constantTermSplitComponentFiniteness_of_parabolicHarishChandraFiniteness
    (parabolicHarishChandraFiniteness_of_arithmetic_and_center
      (arithmeticHarishChandraFiniteness_of_leviCenterRestriction parabolicLeviCenterRestriction)
      parabolicLeviCenterRestriction)

end Langlands.Global
