# Restriction of geometric transfer to a stable semisimple class

Mœglin–Waldspurger, vol. 1, I.5.7, pp. 134–135, use a stable semisimple
class in a K-space and a finite union of stable semisimple classes for each
elliptic datum. `KDiagram.SupportCharts` specifies the parameter charts
relating these sets to the matching rows on each component. The source set
is `stableSemisimpleClass`, using (st1). Its part in a given component can
be empty. The charts must describe the same target set across the components.
Their existence is an assumption.

`SupportCharts.finite_union` applies the target class comparison on the
component of the chosen point. It expresses each target set as a finite union
of stable classes and permits an empty set of representatives. This proves
that the supported stable distributions belong to the global geometric space.
`includeFamily` and `KOrbital.includeAt` are injective inclusions with the dual
measure factors, given by the submodule inclusions in Haar coordinates.

`RawMatches.classSupport` applies the matching equations on each component
injection. The common regular set is dense, so the equations give the support
data for `KOrbital.transferGeom`. `individualAt` is this measured map for one
elliptic datum and `transferAt` is their finite sum. Both use continuous duals
and require no Taylor coefficient models. The measured pairing follows by
summing the componentwise construction for each datum.

The pairing separates measured source distributions. Hence
`transferAll_restrict` identifies `transferAt` with the restriction of the
global transpose, and `ker_transferAt` computes its kernel as the inverse
image of the global kernel. If local coefficient models have been chosen,
`transferAt_eq` compares the two pairing formulas to identify this map with
`Fibers.transferGeom` on the same stable class.
