# Stable chart sums with a common reference measure

The similitude comparison in Clozel (1990), §6.1, pp. 282–285 involves
both a restriction of the multiplier and a change of group coordinates.
The two lemmas here separate the choice of a scale from the transportation
of the orbital integrals.

`chartReferenceEquiv` restricts the chart isomorphism to an ordinary
centralizer and identifies it with the intersection inside the ambient
group. The inverse uses the same two subgroup conditions in reverse order.

`exists_intersection_scale` takes a continuous group isomorphism from a
reference group onto the intersection of an ambient centralizer with the
chart. Haar uniqueness supplies a positive scalar relating the image of
the given reference Haar measure to the intersection Haar measure. Mapping
along the inclusion gives the equality on the ambient centralizer.

`stable_chart_transport` assumes this scaled equality and a family of
measure preserving ambient centralizer isomorphisms which respect the chart
condition and the images of the multiplier levels. For each chart class
above an ambient representative, it requires a map carrying the reference
measure to the given centralizer measure and agreeing on points with the
ambient transport followed by conjugation. Composing the pushforwards and
applying `map_intersectionMeasure` gives exactly the centralizer comparison
needed by `stableLinear_eq_chart_smul`. Transport of the quotient measures
under the chart isomorphism then gives integrability on the original group
and identifies its stable sum with the chosen scalar times the ambient sum
of the spherical extension. The same scale can therefore be used on both
sides when the hypotheses hold for a common reference measure.
