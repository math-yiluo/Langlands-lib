# Coherence and connected tests for polarization preservation

Dual transport through consecutive isomorphisms composes by
contravariance of the chosen dual. Naturality of the dual base-change
comparison makes transport commute with pullback. Applied to the identity,
naturality compares the maps obtained using two presentations of the
changed dual. Applied to a chart comparison, composition of pullbacks
transfers the polarization equation to every map that factors through the
chart.

`DualWitness.transportMap_eq_of_disjointCover` applies the same equations to
a comparison on a disjoint open cover. On a chart the successive pullbacks
identify with the direct pullbacks used by the group-scheme comparison.
The component Hom comparison detects equality of the resulting global
maps. For the actual overlap of a locally Noetherian étale covering scheme,
its connected components form such a disjoint open cover. This proves
`polarizedEtaleDescentCompatible_of_connectedTests`.
