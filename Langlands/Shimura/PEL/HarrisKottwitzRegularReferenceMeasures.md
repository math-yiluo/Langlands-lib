# Reference centralizer measures for the regular Harris count

The finite centralizer factor in Kottwitz's point count is a counting-normalized covolume of the rational centralizer in its finite adelic points. See Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS 5 (1992), equations (19.5)–(19.6). Kottwitz uses these factors in the geometric side in *On the λ-adic representations associated to some simple Shimura varieties*, Invent. Math. 108 (1992), equations (5.1)–(5.2).

`compactSpace_centralizerRationalSliceQuotient` identifies the rational quotient in the centralizer slice with the corresponding centralizer quotient of the Harris group. The latter is compact by the compactness of the rational quotient in the division case.

`nonempty_finiteCentralizerQuotient_of_compactSlice` assumes compactness of the real slice and of the rational quotient in the adelic slice. Projection along the compact real factor embeds the discrete rational subgroup as a closed discrete subgroup of the finite adelic group. The projection induces a continuous surjection on left quotients, so the finite quotient is compact. The compatible measure for finite adelic Haar and rational counting measure is regular and has finite total mass.

`exists_regularStableCentralizerMeasures` chooses the rational representative of a regular stable class as the reference. It chooses Haar measures on the real slice and on both finite factors, forms the product measures, and equips the adelic slice with its compatible rational counting quotient. A compactness hypothesis for the real slice of an elliptic reference gives the corresponding finite counting quotient.
