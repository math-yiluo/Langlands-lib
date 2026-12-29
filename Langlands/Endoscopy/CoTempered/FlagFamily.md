# Specialization of the flag rectangle

The upper comparison in AGIKMS, Theorem 6.5.1, Steps 1 and 2, concerns two chains starting at the same induced module. `Chains.four` uses a common normalized same-Levi family, the literal products of representatives and the products of the left factors to identify the two direct Weyl presentations. It constructs the four intermediate product witnesses. `FlagTorus.Frame.Rectangle.products` identifies all six arrows by evaluation on the inducing carrier and combines the exceptional sets of the six separate chamber comparisons and the local tests.

`UpperSeries.Images.Comparison` records maximal and refined flat integral formulas on one radical with the same reflection. It includes maximal regularity data and the self-dual measure used for the multipliers. `realizes` obtains separate Weyl integral realizations on an open neighborhood by the equivalence with flat tests.

`mixedFamily` supplies the mixed family for the marked diagram. `atZero` applies `mixedSpecialization` to the prescribed long images and preserves the specified bottom map. The scalar is the nonzero extension of `StarFactors.ratio`, with the residual Arthur factor above the Langlands factor. Its inverse occurs in the formula on the long image. Analytic continuation, cancellation and passage to the image use the specialization theorem and the normalized product law.

The hypotheses include the chamber formulas, the local same-Levi tests with a common initial family, the regular and polar presentations, the long images, the two flat integral tests, maximal regularity and injectivity, residual duality, naturality of the identifications and a nonzero test vector. The result does not construct these packet inputs or evaluate the quotient arithmetically.
