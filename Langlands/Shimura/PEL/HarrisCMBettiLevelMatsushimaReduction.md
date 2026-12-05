# Reduction of fixed-level Matsushima to the two analytic comparisons

`cmHarrisBettiLevelMatsushima_of_comparisons` proves
`CMHarrisBettiLevelMatsushimaStatement D C ρ` assuming
`CMHarrisBettiSmoothLevelStatement D C ρ` and
`CMHarrisAutomorphicSmoothLevelStatement D C ρ`.

## Proof

Fix an embedding of the coefficient field into `ℂ` and a cohomological degree. For each
character `χ` of the positive real scalars, `levelTensorCohomologyPresheafMap` takes the
inclusion of the automorphic forms into the smooth functions of character `χ` to a natural
transformation with coefficients in `W_{χ⁻¹}`. The automorphic comparison gives bijectivity
at every compact open level.

The inclusion of the smooth functions of character `χ` into all the smooth functions also
induces a natural transformation with coefficients in `W_{χ⁻¹}`. At a compact open level
its underlying fixed-vector map is injective and contains every fixed vector of
character `χ` in its range. Since the positive real scalars act trivially on the Lie algebra
and by `χ⁻¹` on `W_{χ⁻¹}`, `cohomologyMap_tensorRight_bijective` gives bijectivity on relative
cohomology. The two comparisons thus give a natural isomorphism for each coefficient summand.

`levelTensorCohomologyCharacterInclusion` includes the cohomology with coefficients in
`W_{χ⁻¹}` into the cohomology with coefficients in `W_ℂ`. After restriction along
`(cmHarrisInverseOppositeLevel D).op`, `directSumPresheafDesc` assembles these inclusions.
At each small level the resulting map is bijective by `tensorCharacterSum_bijective` and
`cmHarrisCoefficientCharacterInternal`. Composing its natural isomorphism with the direct sum
of the preceding isomorphisms gives `cmHarrisAutomorphicSmoothLevelIso`. The final comparison
composes the Betti-to-smooth isomorphism with the inverse of this automorphic-to-smooth
isomorphism.

## Derivation

The two analytic hypotheses are the de Rham and automorphic comparisons described in
`HarrisCMBettiSmoothLevelStatement.md` and `HarrisCMAutomorphicSmoothLevelStatement.md`.
The reduction implements the passage between central-character summands and the full
relative cohomology described in `HarrisCMBettiLevelMatsushimaStatement.md`, retaining
naturality in the small levels and their transporters.
