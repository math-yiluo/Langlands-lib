# The nontrivial Weyl parameter of the Borel of GL₂

`minimalReflection` takes a simple root at the minimal standard parabolic and selects its rational reflection representative from the coroot data. The empty set indexing the parabolic is preserved under its action. This gives a self-conjugation of the minimal Levi by `exists_isWeylConjugation_of_image`.

`minimalReflection_parameter` shows that the resulting parameter map differs from the identity parameter map for any Levi retraction. Equality would place the representative in the minimal Levi by `IsWeylConjugation.exists_levi_of_weylParameter_eq`. The minimal Levi is the centralizer of the split torus, so the representative would act trivially on characters. The reflection formula contradicts this, since pairing the image of the root with its coroot gives −2 while the original pairing is 2.

When there is just one simple root, `minimal_lineChart` reindexes `relativeSpectralCorootChart` by `Fin 1`. For the upper triangular Borel of GL₂, `simpleRelativeRoots_eq` identifies the root set with the range of the adjacent simple roots, here indexed by a singleton. This gives `borelRoot`, `borelRoot_unique` and the chart `borel_lineChart`, normalized by pairing with the relative coroot.
