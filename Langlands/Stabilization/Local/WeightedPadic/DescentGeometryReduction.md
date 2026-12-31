# From apartment charts to compatible parabolics for descent

`DescentGeometryReductionStatement` is an internal implication with conclusion
`DescentGeometryStatement`. Its geometric input is
`SemistandardChambersStatement` for the height coordinates of a prescribed
inducing Levi and also for the small height spaces used by `TraceOrbits`.
Its spectral input is `SemistandardTraceOrbitsStatement`, which supplies the
common maximal split torus for the simultaneous construction. The motivation
is to isolate the choices that must be shared across different inducing
representatives from the constructions that can be performed separately on
each fine flat. The conclusion includes the descent section for every Levi
space of nonzero descent coefficient.
