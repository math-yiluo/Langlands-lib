# Chart domains of a disjoint union come from its components

Take a family of saturated affinoid atlas presentations over a complete
ultrametric field. The chosen disjoint union uses their nonempty-chart
replacements. A chart of its saturation is represented by a local domain
of one original parent chart, which determines the component.

`sigmaChartComponent` realizes the given chart domain as a chart domain
in the original presentation of this component. The representing domain
defines a chart of the saturated component replacement. Its image in the
sum has the range of the given chart, so the chart indices agree.
The comparison from the replacement to the original component is a full
quasi-isomorphism and carries that chart to a chart in the original
component. Composing the resulting chart-domain isomorphisms gives the
required comparison. Its composite with the two inclusion arrows is the
original chart-domain inclusion into the sum.

This construction is derived from the coset copies in V. G. Berkovich,
*Étale equivariant sheaves on p-adic analytic spaces*
(1995–1996 manuscript), Construction 1.1.2, printed/PDF p. 2, and the
enlargement of an affinoid atlas by its local domains in Berkovich,
*Étale cohomology for non-Archimedean analytic spaces* (1993),
Proposition 1.2.6, printed pp. 17–18 (PDF pp. 14–15).
