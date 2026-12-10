# L-factors of centered segment parameters

The Langlands parameter lists in `SegmentQuotientParameters` use decreasing
twists. With the segment centered at zero, the twist at index \(i\) of a
segment of length \(r+1\) is \(-r/2+r-i\). In the pair factor the second
list is dualized. Reversing the index of the first list gives the
arguments \(u-(r+s)/2+i+j\) in the reciprocal singleton factors.

`DiscreteSeriesSegmentPairFactorsStatement` applies the rectangular
product identity to the pair L-factors in this form. The remaining
products are the two boundaries of `SegmentPairLFactorCancellation`.
This is the pair L-factor computation in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.7, printed p. 625.
