# Reduction of the discrete-series point assertions to endpoint-pair irreducibility

`DiscreteSeriesPointEndpointReductionStatement` gives the discrete-series
segment diagram at a point over ℝ and ℂ under the endpoint-pair
irreducibility criterion in each field.

For a decreasing fine source, the product arrow has nonnegative real
inversion differences. For the consecutive reversal, each inversion lies
within one segment, so its real difference is also nonnegative. Ambient
regularity and `discreteSeriesRestrictedValue` identify the two given
restricted values with the corresponding ambient normalized values.
Undoing the source permutation in the consecutive arrow restores the
original blocks and parameter. `discreteSeriesCenterStripRange` then
identifies the ranges. The empty segment list uses the base cases of the
range comparison.

`discreteSeriesPointOrderedReduction` uses this inclusion to obtain image
equality and both holomorphy assertions. This combines the segment range
comparison of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*
(1989), Lemma I.8(ii), printed pp. 634–638, with restriction of regular
values and comparison of the induced representations on compact charts.
