# Composition and recognition of strong domain embeddings

A strong domain embedding has an embedding on underlying spaces and
full affinoid-domain pullbacks at every admissible pair of charts.
Restriction from the saturated presentations preserves this property.
It holds for composites on saturated presentations and descends to
composites on the original compatible presentations. An isomorphism
of compatible presentations is a full quasi-isomorphism.

For composition, choose intermediate charts that contain the images.
Compose their represented bounded maps and change to any admissible
target chart. For restriction, identify the original bounded maps
with the corresponding maps of the saturation.

For an embedding from a saturated presentation with a greatest
chart, that chart covers the source. Its image is a represented
domain in a target chart, so target saturation supplies the chart
of the image. `greatestChartDomainComparison` constructs this
chart and an isomorphism over the target. Factor through the chart
domain after refining the source and invert the two quasi-isomorphisms
to obtain the localized comparison.

These constructions use the extension and composition of strong
morphisms in V. G. Berkovich, *Étale cohomology for non-Archimedean
analytic spaces* (1993), Propositions 1.2.6 and 1.2.8, printed
pp. 17–18 (PDF pp. 14–15), and the full quasi-isomorphism condition
in Definition 1.2.9, printed p. 19 (PDF p. 16).
