# A common weighted integral for the covering Levi

This module derives the sum over twists in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, pp. 153–155, from the class and measure
comparisons. It keeps the orbital integrals independent of the transfer
factor until the last finite sums.

`SurvivingClasses.contribution` sums the original terms of a twist after
multiplication by their component orders. `average` sums `fibre` over the
group classes. Each labelled term contributes exactly once to the resulting
double sum, leaving the reciprocal of the number of twists outside it.

`CoveringLevi.IntegralFamily` packages the projection, heights, measures and
integral expansion for arbitrary factors on the faces. `ofOriginal` constructs
it from the exponential decomposition, comparison of the regular data,
twist and Jordan charts, compact volume normalizations and level evaluations.
It uses `ClassChart.agrees_of_standard` to obtain agreement of the original
measures and then `original_expansion` to make one simultaneous choice.

`total` is the sum of the face integrals at a fixed rational index with the
geometric descent coefficients. For a pinned alignment `sum_coefficient`
reindexes the contribution through the refined indices. `sum_matched` then
uses the factor comparison to extract the twist scalar. Thus `transferred`
writes the whole sum as the product of the average scalar and the sum of
the common Lie factors times `total`.

For a `WeightedMotion` and a rational Levi correction carrying one point to
another, `measure_motion` compares the quotient measures by going back to
the stabilizers of one twist. `total_eq` evaluates both sums over faces as
single weighted integrals on the cover. The motion preserves the weight and
lattice and the quotient map preserves measure, giving equality of the sums.
This proof makes no assertion of individual invariance for each face.
