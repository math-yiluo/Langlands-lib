# Hecke compression from a smooth model

`HasModelMap` records a nonzero linear intertwiner from a model into a
Hilbert representation. Its definition does not require smoothness,
irreducibility or finiteness of multiplicity. The applications concern an
irreducible norm-preserving ambient action restricted by a homomorphism
whose image together with its centralizer generates the ambient group.

`HasModelMap.dense` applies the centralizer argument of
`KPDiscreteFiniteComponentProof` to an arbitrary such homomorphism. The local
group preserves each intertwiner range. The centralizer takes each range to
another intertwiner range. The closed sum is therefore invariant under the
ambient group and is nonzero by the model map, so it is the whole space.

For a smooth model and a compact open subgroup, `exists_fixed` shows that a
nonzero ambient fixed space forces a fixed vector of the model with nonzero
image under some intertwiner. Indeed, `UnitaryOccurrence.map_averageMap`
identifies smooth averaging with orthogonal projection on every intertwiner
range. If all such images vanished then density would force the projection
to vanish everywhere.

For an admissible model, `small` applies `kpIsotypicHeckeBound` at compact
open subgroups inside arbitrary identity neighborhoods, assuming these
subgroups exist. The same bound gives `scalar` when the dimension of the
fixed space in the model is at most one. These criteria supply the two
compression conditions used in `KPLeviPlaceHecke`.
