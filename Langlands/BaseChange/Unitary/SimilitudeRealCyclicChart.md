# Cyclic product coordinates at infinity

For each choice of `SimilitudeGlobalArchimedeanCharts`, the real adelic group of the restriction of scalars is continuously isomorphic to a product of $l$ copies of the lower real adelic group. Under the isomorphism the generator acts by cyclic shift and the unit of restriction becomes the constant tuple. The ordered product of the coordinates is `similitudeRealNorm`. It is also the initial coordinate of `similitudeOrderedNorm` for the real generator.

This is a consequence of the chart identities in `SimilitudeGlobalTests`. Grouping both the scalar and compact coordinates by the cyclic index gives the product. The norm calculation uses the cyclic order on the compact factors, as in `SimilitudeArchimedeanNormConjugacy`. The initial coordinate identifies the two norm conventions used for the real orbital comparison.
