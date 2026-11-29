# From closed standard-block images to closed scalar principal-series images

`RealStandardClosedImageStatement` asks for a rank-matched real standard-block quotient and embedding of each irreducible admissible real Harish-Chandra module. Their algebraic composite must extend between the genuine smooth standard-block carriers with closed range.

`realPrincipalSeriesClosedImage_of_standardClosedImage` transfers this condition to the scalar series used in `RealPrincipalSeriesClosedImageStatement`. Precompose the standard-block map with the surjective smooth scalar presentation of its source. Postcompose with the closed smooth inclusion of its target into the scalar series of its position characters. Precomposition leaves the range equal to the given range before the inclusion. The closed embedding sends that range to a closed subset.

On the algebraic carriers, restrict these two maps using `compactFiniteEquiv`. Compact equivariance preserves finite orbit spans, and differentiating the full-group identities gives the real Lie compatibility. The ascending quotient lifts all compact-finite vectors, and the position inclusion is injective, so the resulting factorization has an algebraic quotient and embedding. The continuous composite agrees with it on the compact-finite part.

This transfer uses the closed image formulation between standard modules in Casselman, *Canonical extensions of Harish-Chandra modules to representations of G*, Theorem 10.4, with the Library's scalar presentation and compact position inclusion.

The fixed-rank formulation `realPrincipalSeriesClosedImageAt_of_standardClosedImageAt`
uses the same construction for one group at a time. Applying it at every
rank gives `realPrincipalSeriesClosedImage_of_standardClosedImage`.

`realPrincipalSeriesClosedImageFor_of_standardClosedImageFor` performs this construction for one specified algebraic module with the indicated closed standard presentation.
