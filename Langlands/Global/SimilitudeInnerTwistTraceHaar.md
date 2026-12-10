# Trace-compatible Haar measures for a hermitian twist

The function `localSimilitudeTraceBaseMass` gives the mass of the local
level-one subgroup of a full order in the regular-trace normalization and
with deep congruence-volume factor one. The mass is positive and finite by
compactness and openness of the subgroup.

For a hermitian twist of a second-kind involution on a finite-dimensional
simple rational algebra, the two base masses agree at almost every finite
place. The order-preserving intertwiners give equality of the local
group-to-Lie volume ratios at level one. Both order Lie lattices have mass one
at almost all places because their masses are the square roots of local
absolute values of nonzero rational trace Gram determinants.

`exists_traceCompatible_localTraceProducts` uses the inverse of the original
group's base masses as common factors and uses normalization constant one.
The normalized base product is one for the original group, and for its twist
it is a positive finite product. The resulting finite adelic Haar measures
combine with the real Haar measures of trace density one through
`sliceProductMeasure`. The common finite factors and the matching real
densities yield `AreTraceCompatible` at the supplied stable order.
