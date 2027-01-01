# Geometric comparison in the coordinates of a diagram

The deformation argument of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.4.4–8, pp. 303–309 uses the central
map and diagram of I.1.7(1) and I.1.10(5)–(6), pp. 10–14. This module
combines `CutTori`, `DiagramArcs` and `PinnedCenters` for that argument.
The comparison is conditional on the following realizations.

## Inputs

Fix induced data and their class spaces over a nonarchimedean local
field of characteristic zero. Use the point models, pins, changes of
torus coordinates, orbital integrals and Haar measures in `PinnedCenters`.
Take a projected chart for the ordinary integral. This fixes a source
root datum, an action, an invariant Levi cut and a basis of the image
lattice of the absolute characters. `ProjectedChart.tighten` sets the
exceptional characters equal to the chart's own set, retaining all
its integral formulas.

`PinnedCenters.DiagramData` supplies the torus diagram, ambient root
table with its least periods, target cut with a basis, and identifications
of the two absolute character lattices with those of the pinned tori.
The source twist occurs in the given action. A target weight vanishes
on the target flat exactly when its pullback vanishes on the source flat.
The two central maps are given by the corresponding lattice restrictions.
The absolute source roots are the adjoint roots in the ambient group,
and the pullback between the full pinned tori agrees with the transpose
of the diagram quotient.

## Comparison

In `DiagramData.restriction`, `centerMap_restriction` identifies the
induced matrix $R$ on central characters. `roots_mem` uses
`centerMap_roots` to put all nonzero source adjoint roots in the
exceptional set of the tightened chart. The bound on the number of
absolute roots in that chart and the induced datum's `ExponentialBound`
allow `Diagram.pairedArcs` to construct `pair`. Its two arcs correspond
under the map with matrix $R$. This uses the prime-to-residue-characteristic
orbit factors, including the doubled factors, and needs no additional
lower bound of five on the residue characteristic.

Assume auxiliary rows and class lifts, matched equisingular slices,
and projected auxiliary charts whose exceptional characters lie in the
target set. `DiagramData.eq_iff_regular` applies `PinnedCenters.eq_iff_regular`
with the restriction, root inclusion and arc pair just constructed.
Equality of the endoscopic and transferred linear forms on the stable
geometric subspace is equivalent to equality of the two sums at every
ambient regular index.

For a stable distribution supported on finitely many orbits, `compare`
uses `mem_stable_iff` to evaluate this equality at the distribution.
`geometricTransfer` and `orbitalSupport` give finite orbital support of
its transfer. Construction of the pinned models, diagram and integral
charts is outside this implication.
