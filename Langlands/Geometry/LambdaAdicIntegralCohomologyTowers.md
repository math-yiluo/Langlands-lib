# The tower comparison for integral direct-image cohomology

Limits commute with the integral stage lift. The level comparisons
therefore give a map from the lift of limit étale cohomology to the limit
of the cohomology of the integral levels. When the levels have invertible
units and the integral cohomology projection map is invertible, the
composite with its inverse gives the isomorphism
`integralTowerCohomologyIso`. After a projection this is exactly
`integralLevelCohomologyMap` applied to the corresponding étale cohomology
projection.

The integral levels of a lisse reduction system have epimorphic successor
transitions. The transitions of the étale system are epimorphisms by
geometric stalk surjectivity, and the universe lift and the left adjoint
`levelTail` preserve them. If \(X\) is proper, the étale cohomology of each
finite locally constant level is finite by `properEtaleFiniteness`
(SGA 4, Exposé XIV, Corollaire 1.2). The level comparison carries this
finiteness to integral direct-image cohomology.
