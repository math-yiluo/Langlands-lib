# Additivity of geometric genus

`curveGeometricGenus_eq_arithmeticGenus_reducedNormalization` computes the
geometric genus using the componentwise normalization of the reduced extension
to the algebraic closure. The relative normalization in the smooth locus gives
the same scheme over the extended field.

`curveGeometricGenus_eq_sum_components` uses the partition of the irreducible
components after this scalar extension and reduction. The cohomology dimension
of the componentwise normalization adds over the parts. Applying the same
normalization comparison to each original reduced component gives the sum of
their geometric genera, as in
[Stacks Project, Algebraic Curves, Lemma 18.1](https://stacks.math.columbia.edu/tag/0CE1).
