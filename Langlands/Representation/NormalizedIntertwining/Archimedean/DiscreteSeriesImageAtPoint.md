# The discrete-series reversal image for values of the full family

`discreteSeries_imageAtPoint_of_inputs` uses the image part of the point assertion of
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.8 (ii), printed pp. 634–638.
It chooses the segment quotients using `SegmentQuotientExistenceFor` and takes the
permutation on the reversed segments to be the identity. Each value of the full family
gives a value on the affine parameter domain by pullback of a presentation that is
regular at the point. The image inclusion in `DiscreteSeriesSegmentDiagramAtPointFor`
then gives an inclusion of linear map ranges. The comparison as functions on `GL_N(F)`
identifies elements of the common induced submodule.
