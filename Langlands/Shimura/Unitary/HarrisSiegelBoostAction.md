# The split action in logarithmic Siegel coordinates

The homogeneous Siegel change of coordinates takes the first and last entries to their sum and the last-minus-first difference. These two coordinates of the split boost have eigenvalues \(e^s\) and \(e^{-s}\), respectively. The other coordinates are fixed. Dividing by the new last entry gives the affine action
\[
(w_0,w')\longmapsto(e^{2s}w_0,e^s w').
\]

`harrisSiegelLogarithmicBoostAction` uses this identity to compute the split action on the logarithmic coordinates. The Siegel height is multiplied by \(e^{2s}\), so \(\tfrac12\log h\) increases by \(s\). The normalizations \(\operatorname{Im}(w_0)/(2h)\) and \(w'/\sqrt h\) are invariant.
