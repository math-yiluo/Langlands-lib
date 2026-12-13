# Orbital weights on sections

Restrict the all-point measures to the locus where the centralizer has a largest compact open subgroup. On this locus the normalization agrees with `RegularOrbitalMeasures.IsNormalized`, so `orbitalConj` gives conjugacy invariance. Pointwise vanishing along any orbit also gives zero integral, independently of normalization.

When the centralizer is constant, normalization fixes its measure and compatibility fixes the quotient measure. This is the slice argument of `RegularOrbitalProfilesFromCharts` for a single chosen quotient. The image of a nonempty compact open set of conjugators in that quotient has positive finite mass by `IsCompatible.measure_pos_lt_top`. A function restricting along the orbit to the indicator of this image times the desired value divided by its mass therefore realizes that value.
