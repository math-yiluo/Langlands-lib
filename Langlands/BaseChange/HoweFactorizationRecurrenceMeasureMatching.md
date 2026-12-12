# Matching the centralizer measures in two Howe descents

The twisted and ordinary Howe descents use different adapted coordinates
on the same ambient extension. The upper restriction map in these
coordinates is restriction of scalars conjugated by the two changes of
basis. The lower groups embed into their respective upper groups by the
inverse commutant charts.

`howeFactorizationRecurrenceMeasureMatching` assumes the two descended
measures recover their upper centralizer measures through these charts.
It also assumes upper compatibility under restriction and an
identification of the lower field multiplication matrices. It concludes
that the descended measures are compatible under lower restriction
after transporting the ordinary measure through the lower group
isomorphism.

Each route lifts multiplication matrices to multiplication by the same
field unit in the upper group. This verifies the diagram on the
centralizer, since regularity there expresses every commuting matrix
as multiplication by a field unit. The inverse commutant chart is a
homeomorphism onto a closed subgroup of the upper group, so its
inclusion is a measurable embedding. Composing the pushforwards and
applying `howeFactorizationRecurrenceMeasureComparison` gives the
lower measure identity.

This comparison implements the compatibility of the centralizer
measures used when applying descent to both sides of the germ identity.
[Waldspurger (1991), §§VII.2 and VIII.1](https://doi.org/10.4153/CJM-1991-049-5)
