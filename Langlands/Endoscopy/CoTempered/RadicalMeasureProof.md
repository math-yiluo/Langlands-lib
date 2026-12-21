# The common product measure

`MainDiagram.radicalMeasure` proves `RadicalMeasureStatement`. For a
continuous map of the form
$$
 (x,y)\longmapsto c(a+x,t(x)+y)
$$
first apply the inverse chart. The resulting map of the two blocks is
continuous, so its second component gives a measurable family of
translations. `MeasurePreserving.skew_product` applied to translation by
$a$ and these fiber translations gives the original product measure.
Mapping back by $c$ proves the central shear assertion by taking $a=0$.
Both left and right multiplication have this form by the chart law.
Finiteness on compacts and positivity on open sets pass through the
homeomorphism, giving a right invariant Haar measure.

A measurable embedding computes the mass of the image box by its
preimage. The product and finite power formulas give $\mu(S)^{d+e}$.
The radical inherits local compactness and second countability through
the chart. By Haar uniqueness, any other Haar measure is a scalar
multiple of this one. If the box masses agree, cancellation of the
positive finite mass makes this scalar one.

Finally `radicalCoordinates` tests each operator on the radical at the
identity. Apply `hasIntegral_map_equiv_iff` to the measurable equivalence
of the chart. This transports both convergence of the scalar tests and
their values, preserving the specified representing vectors.
