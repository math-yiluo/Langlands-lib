# Absolute active-coordinate series on a face tube

`HasChamberFaceLogarithmicSeries` describes the expansion of a holomorphic
continuation on a deep active half-plane domain. Its coefficient functions
are holomorphic in the central and complementary coordinates on the face
parameter domain. Each active period character is nonzero and contributes
the logarithm of that character shifted by a clearing degree. The
nonnegative Taylor multi-indices give the rest of the exponents within
that block.

`hasChamberFaceLogarithmicSeries_of_continuation` decomposes the finite
dimensional continuation space into joint generalized eigenspaces for the
active periods. On each component, `ChamberFaceAmplitudeGrowth` gives a
jointly holomorphic cleared amplitude. The parameter Taylor expansion of
its logarithmic polynomials is absolutely summable for each parameter and
active point. Absolute summability over the product of the finite
character set and the Taylor indices follows by summing the norms in
each block. Linearity of evaluation identifies the sum with the
continuation.

This is the active-coordinate part of the expansion method of Casselman and
Miličić, *Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Math. J. 49 (1982), §§5–6.

`HasChamberFaceLogarithmicSeriesOn` specifies a collection of parameter
sets on which the series admits summable majorants for every fixed
active argument. The continuation theorem gives all compact subsets of
the parameter domain. For each such subset apply `exists_normalSeries`
to each block, take the absolute value of each majorant, and combine
them using finiteness of the set of blocks.
