import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof
import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinRegularLabelsReduction
import Langlands.Global.AdelicEisensteinSystemDominationProof
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction
import Langlands.Global.AdelicLocalFinitenessProof
import Langlands.Global.AdelicSquareIntegrableInducedExponentSignsReduction
import Langlands.Global.AdelicSquareIntegrableInducedRayGrowthReduction
import Langlands.Global.AdelicSquareIntegrableInducedSiegelGrowth

/-!
# Subunitary exponents of constant terms of Eisenstein series at unitary parameters

This module proves `EisensteinUnitaryExponentStatement` (Lapid 2011, Proposition 4, (13) and
Lemma 6; Delorme 2023, (4.2)–(4.4)) by composing proved Library results:

* the Fréchet-valued meromorphic continuation of Eisenstein series (Bernstein–Lapid 2024,
  Theorem 2.3 (1)), from the principle of meromorphic continuation, the local finiteness theorem
  and the domination of the system of §8.4;
* the regular affine exponent labels of the constant terms, from the automorphic exponent
  decomposition and the signs of the exponents of square-integrable inducing forms;
* the extension of the shift equations from regular parameters to the unitary axis
  (`eisensteinUnitaryExponentFrechetReduction`).
-/

namespace Langlands.Global

open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions

/-- Meromorphic continuation of Eisenstein series over number fields in `Type`, with values in
the Fréchet spaces of functions of uniform moderate growth (Bernstein–Lapid 2024,
Theorem 2.3 (1)). -/
private theorem eisensteinMeromorphicContinuation_zero :
    EisensteinMeromorphicContinuationStatement.{0} :=
  eisensteinMeromorphicContinuation_of_analyticSystem meromorphicContinuationHolomorphic
    (eisensteinAnalyticSystem_of_localFiniteness_of_domination uniformGrowthLocalFiniteness
      eisensteinSystemDomination)

/-- Square-integrable inducing forms have logarithmic Siegel chamber growth: the case of the
empty list of derivatives in `squareIntegrableInducedFormSiegelGrowth`. -/
private theorem squareIntegrableInducedChamberGrowth :
    SquareIntegrableInducedChamberGrowthStatement := by
  intro F _ _ G _ _ _ K N d rho hsmooth hcalc hKmax fam hK J φ hφ T₀ j hS
  exact squareIntegrableInducedFormSiegelGrowth F G K rho hsmooth hcalc hKmax fam hK J φ hφ T₀ j
    hS []

/-- The constant-term exponents of square-integrable inducing forms have the signs of Lapid
2011, Lemma 6. -/
private theorem squareIntegrableInducedExponentSigns :
    SquareIntegrableInducedExponentSignsStatement :=
  squareIntegrableInducedExponentSignsReduction
    (squareIntegrableInducedRayGrowthReduction squareIntegrableInducedChamberGrowth)

/-- The regular affine exponent labels of the constant terms of Eisenstein series. -/
private theorem eisensteinConstantTermExponentLabels_of_signs :
    EisensteinConstantTermExponentLabelsStatement :=
  eisensteinRegularLabelsReduction
    (automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness
      (parabolicHarishChandraFiniteness_of_arithmetic_and_center
        (arithmeticHarishChandraFiniteness_of_leviCenterRestriction parabolicLeviCenterRestriction)
        parabolicLeviCenterRestriction))
    squareIntegrableInducedExponentSigns

/-- **Subunitary exponents at unitary parameters** (Lapid 2011, Proposition 4, (13) and Lemma 6;
Delorme 2023, (4.2)–(4.4)). The constant terms of the Eisenstein series of a square-integrable
inducing form at unitary parameters in a compact set satisfy subunitary shift equations of one
common degree, along every standard parabolic of every standard family. -/
theorem eisensteinUnitaryExponent : EisensteinUnitaryExponentStatement :=
  eisensteinUnitaryExponentFrechetReduction eisensteinMeromorphicContinuation_zero
    eisensteinConstantTermExponentLabels_of_signs

end Langlands.Global
