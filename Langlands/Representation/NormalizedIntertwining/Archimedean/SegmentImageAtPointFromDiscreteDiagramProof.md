# Proof of the image inclusion from the discrete-series point diagram

`segmentImageAtPointFromDiscreteDiagram` takes the discrete-series point
diagram in each field and applies `segmentImageAtPointFor_of_cocycle_inputs`.
The regularity inputs come from `temperedHolomorphy` and
`discreteSeriesHolomorphy`. The remaining geometric inputs come from
`segmentQuotientExistence` and `refinedIntertwiningAtPoint`.

The refined compositions are on discrete-series blocks. They use
`realDiscreteSeriesNormalizedCocycle` and
`ComplexAdjacent.discreteSeriesNormalizedCocycle_complex`. The coarse
composition is length-additive by
`segmentReversal_mul_length_of_parameter_gap`. Its regular values compose by
`realNormalizedCocycleAt_of_lengthAdditive` and
`complexNormalizedCocycleAt_of_lengthAdditive`. Composition with the identity
is length-additive as well, so these same results identify restricted values
with regular full values.

The reduction factors both refined arrows through the grouped discrete-series
diagram and a common return arrow. It transports the resulting range
comparison using the pointwise refinement isomorphisms and finite compact
multiplicities. This implements the discrete-series regrouping of
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.11 (ii), printed
pp. 641–643, using the point diagram of §I.8, pp. 633–638.
