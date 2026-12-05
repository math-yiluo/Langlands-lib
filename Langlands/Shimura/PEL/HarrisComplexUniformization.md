# Continuity of the period comparison and the complex uniformization

- `cmHarrisPeriodContinuity` proves `CMHarrisPeriodContinuity`: the period
  comparison is continuous on the complex points of every small level. Around a
  complex point `p₀`, take the corresponding complex point of the base change
  `X_V ×_F ℂ` (smooth over `ℂ`), a connected affine chart `U` on which the
  structure map has constant relative dimension (`exists_connected_affine_chart`),
  and its component through the point, which is affine
  (`isAffineOpen_of_isClopen`) and smooth of the same relative dimension. The
  chart class at the point has a representative with a Weil frame
  (`HarrisNumericalWeilLevel.classOf_surjective`), and the universal family has a
  period neighborhood `N` at the point (`complexPeriodFamilies`). By
  `chart_period_continuous` the comparison is continuous on `N`, and the complex
  points of `N` form an open neighbourhood of `p₀`
  (`isOpenEmbedding_complexChartPoints` and openness of `N`), so the comparison
  is continuous at `p₀`.
- `cmHarrisComplexUniformizationOfInputs` is the `CMHarrisComplexUniformization`
  obtained from the pointed period comparison with this continuity
  (`cmHarrisPointedPeriodComparison`) by `cmHarrisComplexUniformizationOfPointedComparison`,
  which upgrades the continuous bijections to homeomorphisms using compactness
  of the complex points of the projective level schemes and the Hausdorff
  property of the arithmetic quotients.
- `cmHarrisComplexUniformization_of_inputs`: `CMHarrisComplexUniformizationStatement`
  holds given a complex exponential system and proofs of
  `ComplexPolarizationRiemannStatement`, `HarrisRealHodgeComparisonStatement`,
  `ComplexRiemannStatement` and `HarrisFormArithmeticStatement`. This module takes
  these as hypotheses and does not prove them.

The result is the complex uniformization `X_V(ℂ) ≅ I × Sh_V(ℂ)` of M. Harris and
R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), §III.1, printed pp. 91–92, with the index `I` the classes of rational
forms (classically `ker¹(ℚ, G)`; compare R. E. Kottwitz, *Points on Some Shimura
Varieties Over Finite Fields*, J. AMS 5 (1992), §8).
