# Common normalization for stable sums on a chart

The comparison of orbital measures in Clozel (1990), §6.1, pp. 282–285
requires the same change of scale on both sides. This module isolates two
facts about the normalizations in `ChartOrbitalDisintegration`.

The intersection measure is the pushforward of the Haar measure on the
intersection into the ambient centralizer. An isomorphism carrying the
ambient centralizer measures to each other preserves these intersection
measures if it identifies both chart conditions and multiplier unit sets.
Indeed, the two unit sets have quotient mass one. Compatibility of the
quotient measures then gives equality of the subgroup measures after
transport. Pushing forward to the ambient centralizers gives
`map_intersectionMeasure`.

For the stable sum, suppose that multiplying every given chart centralizer
measure by a positive scalar $d$ gives the corresponding transported
intersection measure. Choose compatible quotient measures for the scaled
centralizers and apply `stableLinear_eq_chart`. The original quotient
measures equal $d$ times these new quotient measures by the compatibility
scaling formula. Thus the original chart orbital integrals converge and
their sum equals $d$ times the ambient sum.
