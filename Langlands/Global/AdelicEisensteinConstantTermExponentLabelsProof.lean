import Langlands.Global.AdelicEisensteinRegularLabelsReduction
import Langlands.Global.AdelicSquareIntegrableInducedExponentSignsReduction
import Langlands.Global.AdelicSquareIntegrableInducedRayGrowthReduction
import Langlands.Global.AdelicSquareIntegrableInducedSiegelGrowth
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof

/-! # Exponent labels of constant terms of Eisenstein series -/

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- The exponent labels of the constant terms of Eisenstein series. -/
theorem eisensteinConstantTermExponentLabels : EisensteinConstantTermExponentLabelsStatement :=
  eisensteinRegularLabelsReduction
    (automorphicExponentDecompositionReduction.{0}
      (parabolicHarishChandraFiniteness_of_arithmetic_and_center.{0}
        (arithmeticHarishChandraFiniteness_of_leviCenterRestriction.{0}
          parabolicLeviCenterRestriction.{0})
        parabolicLeviCenterRestriction.{0}))
    (squareIntegrableInducedExponentSignsReduction
      (squareIntegrableInducedRayGrowthReduction
        (fun F _ _ G _ _ _ K _ _ rho hsmooth hcalc hK fam hK' J φ hφ T₀ j hS =>
          squareIntegrableInducedFormSiegelGrowth F G K rho hsmooth hcalc hK fam hK' J φ hφ T₀ j hS
            [])))

end Langlands.Global
