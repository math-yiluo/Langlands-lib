# Complex entry measures in boost coordinates

The rectangular measure `signatureBoostCrossMeasure` is the product of
plane Lebesgue measures over the pairs of row and column indices.
Regrouping the real coordinates by entry preserves product measure,
as seen on coordinate rectangles. On each pair of real coordinates,
`Complex.volume_preserving_equiv_pi` identifies the inverse of the
real and imaginary coordinate map with plane Lebesgue measure. The
coordinate map of the rectangular basis is the product of those maps.

For \(a>0\), the map \(z\mapsto a|z|^2\) sends plane Lebesgue measure
to \(\pi/a\) times Lebesgue measure restricted to \((0,\infty)\).
The preimage of \((-\infty,t]\) is a closed disk of radius
\(\sqrt{t/a}\) for \(t\geq 0\) and is empty for \(t<0\).
The formula for disk volume therefore gives the same mass for these
intervals under the two measures. Taking differences gives agreement
on bounded half-open intervals, which determine the measure.

The map `signatureBoostWeightedNormSq` sends a block \(B\) to the array
with entries \(a_{ij}|B_{ij}|^2\). For positive weights, taking the
product of the one-entry pushforwards gives Lebesgue measure on the
positive orthant times \(\prod_{ij}(\pi/a_{ij})\). The formula also
covers an empty set of entries, using the empty product.
