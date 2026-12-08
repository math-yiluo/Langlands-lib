# Logarithmic height and normalized horospherical coordinates

For Siegel height \(h=\operatorname{Re}(w_0)-\sum_{i>0}|w_i|^2>0\), the coordinates in `harrisSiegelLogarithmicCoordinates` are
\[
\left(\tfrac12\log h,\ \frac{\operatorname{Im}(w_0)}{2h},\ \frac{w'}{\sqrt h}\right).
\]
`HarrisSiegelLogarithmicMeasureStatement` gives \(4\) times product Lebesgue measure in these coordinates when the Siegel domain carries the density \(h^{-(n+2)}\).

The proof first subtracts the squared transverse norm from the real coordinate \(w_0\). This translation at each fixed \(w'\) preserves Lebesgue measure. With height fixed, the normalizations of \(w'\) and the imaginary coordinate leave the density \(2\,dh/h\). The substitution \(h=e^{2s}\) then gives \(4\,ds\).
