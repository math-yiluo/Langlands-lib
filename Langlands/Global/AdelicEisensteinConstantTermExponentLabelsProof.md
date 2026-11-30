# Exponent labels of constant terms of Eisenstein series

Module `Langlands.Global.AdelicEisensteinConstantTermExponentLabelsProof`.

`eisensteinConstantTermExponentLabels` proves `EisensteinConstantTermExponentLabelsStatement`
(module `Langlands.Global.AdelicEisensteinConstantTermExponentLabelsStatement`). It uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Proof

The theorem composes the following results:

1. `eisensteinRegularLabelsReduction` (module
   `Langlands.Global.AdelicEisensteinRegularLabelsReduction`) proves
   `EisensteinRegularLabelsReductionStatement`. This is
   `AutomorphicExponentDecompositionStatement.{0} → SquareIntegrableInducedExponentSignsStatement →
   EisensteinConstantTermExponentLabelsStatement`.
2. The exponent decomposition: `automorphicExponentDecompositionReduction.{0}` (module
   `Langlands.Global.AdelicAutomorphicExponentDecompositionReduction`) derives
   `AutomorphicExponentDecompositionStatement.{0}` from parabolic Harish-Chandra finiteness
   `Langlands.Automorphic.GroupSchemeFunctions.ParabolicHarishChandraFinitenessStatement.{0}`.
   That finiteness is obtained as `parabolicHarishChandraFiniteness_of_arithmetic_and_center`
   (module `Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction`) applied to two
   inputs. The first is `arithmeticHarishChandraFiniteness_of_leviCenterRestriction` (module
   `Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction`) applied to
   `parabolicLeviCenterRestriction`. The second is `parabolicLeviCenterRestriction` itself (module
   `Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof`).
3. The signs of the inducing exponents: `squareIntegrableInducedExponentSignsReduction` (module
   `Langlands.Global.AdelicSquareIntegrableInducedExponentSignsReduction`) derives
   `SquareIntegrableInducedExponentSignsStatement` from `SquareIntegrableInducedRelativeRayGrowthStatement`.
4. The relative ray bound: `squareIntegrableInducedRayGrowthReduction` (module
   `Langlands.Global.AdelicSquareIntegrableInducedRayGrowthReduction`) derives the body of
   `SquareIntegrableInducedRelativeRayGrowthStatement` from
   `SquareIntegrableInducedChamberGrowthStatement`.
5. Chamber growth: `squareIntegrableInducedFormSiegelGrowth` (module
   `Langlands.Global.AdelicSquareIntegrableInducedSiegelGrowth`) proves Siegel chamber growth of
   every iterated derivative of a square-integrable inducing form. The empty derivative word `[]`
   gives `SquareIntegrableInducedChamberGrowthStatement`, since
   `adelicIteratedDirectionalValue hsmooth [] φ = φ` holds by definition.

## Relation to the sources

The statement is the description of the exponents of the constant terms of Eisenstein series
in E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*
(2011), Proposition 4, (12), (13) and Lemma 6, and in P. Delorme, *On the spectral theorem of
Langlands* (2023), (4.2)–(4.4). The source references for the individual steps are on the
Markdown pages of the modules listed above.
