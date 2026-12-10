# The leading segment and the decreasing remainder

`DiscreteSeriesLeadingSegmentSplitStatement` concerns a segment with maximal
upper real endpoint, indexed first, and a fine order \(u\) in which the real
exponents are weakly decreasing. Let \(e\) extract the entire first segment
in the opposite order, \(R\) reverse its initial interval, \(w\) reverse
each segment, and \(v=wue^{-1}\). Under `leadingSegmentPositions`, the
permutation \(u(Re)^{-1}\) splits as \(1\oplus q\), where \(q\) orders the
tail exponents by decreasing real part. The product \(vR\) splits as
\(\operatorname{rev}\oplus(w_{\mathrm{tail}}q)\), with
\(\operatorname{rev}\) reversing the first segment.

The proof uses `discreteSeries_leadingSegmentRemainder` to identify the
action on the first interval. The extraction preserves the relative order
of its complement, so the induced tail permutation inherits the decreasing
order from \(u\). The segment parameter restricts along the tail labels
without changing any exponents. The final formula multiplies the two
permutations in the leading and tail coordinates.

This is the permutation decomposition for the reduction to the remaining
segments in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales
scientifiques de l'École Normale Supérieure 22 (1989), Lemma I.8(ii),
printed pp. 636–638.
