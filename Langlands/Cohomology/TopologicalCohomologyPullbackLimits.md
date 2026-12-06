# Ordinary cohomology pullback and limits of sheaves

A compatible family of inverse-image coefficient morphisms along a
continuous map gives two pullbacks. `cohomologyPullbackOfDiagram` applies
ordinary cohomology pullback at each stage. `limitPullbackCoefficientMap`
is the induced coefficient morphism from the inverse image of the limit
sheaf to the limit of the target sheaves.

`cohomologyLimitPost_pullback` identifies the two paths from the
cohomology of the source limit sheaf to the limit of cohomology of the
target sheaves. The comparison maps are the canonical `limit.post` maps.
The proof checks each limit projection using naturality of the ordinary
cohomology pullback.
