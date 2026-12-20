# Choosing paired measures on the whole regular graph

`PairedLocalMeasuresStatement` starts with two `StableLieFamily` objects over
one local field. Assume the good prime condition on the residue characteristic,
the unit conditions in the separable closure, and a regular parameter
equivalence inducing toral transport on representatives.

The two families can be equipped with new measures so that `PairedAt` holds
at **every** parameter and its image. Each parameter on either side uses a
single torus with its reduction measure at all nodes and ordinary classes, as
expressed by `ReducedAt`. The measure systems are chosen once for the whole
graph. The replacements made by `withMeasures` leave the geometric data,
Euclidean frames, orbit representatives and unramifiedness unchanged.

This is a construction based on `LocalStabilizerChart`, `RestrictedChart` and
`TorusLieMeasure`. Each node restriction is injective by
`ParameterRestriction.injective`, so choices at different parameters are
consistent on the image of the restriction. The regular parameter equivalence
allows the same procedure on the second side using transported representatives.
`ToralCentralizers` and `PairedReductionHaar` explain why the resulting measures
correspond. No comparison of orbital integrals is assumed here.
