# Directed indices of full pointwise alcove fixers

`alcoveIndex` proves `AlcoveIndexStatement`. It applies the comparison
in `FacetAlcoveIndexReduction` to `Iwahori.fixerStepBound`, the local
upper bound for a grid step, and `Iwahori.cocharacterIndexBound`, the
lower bound for integral displacements. Thus the index of the intersection
of two full pointwise alcove fixers in the first equals the corresponding
index of the depth-zero Lie lattices. `Chart.Realizes.alcoveFixer_relIndex`
gives this equality with explicit arguments for the chart and coordinates.
