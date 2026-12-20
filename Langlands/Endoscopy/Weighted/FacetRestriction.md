# Restriction with the torus fixed

Suppose $S\subset R$ and use the full character lattice for both systems.
`Transport.Restricts` requires the same character action and the restriction
of the root permutations, shifts, and initial coefficients to $S$.
`Transport.Restricts.position` applies the ambient position equation to
the included root and rewrites by the permutation and shift identities.
Thus the same position gives filtration bounds for the smaller system.

`Chart.Subsystem` tests a closed connected reductive subgroup $j:H\to G$
using only the ambient chart. The chart torus on separable-closure points
must be contained in the subgroup. The geometric differential has image
precisely the vectors whose root coordinates vanish off $S$.

With a chart for each group, `Chart.Restricts` asks for the ambient torus
points to lift to torus points with the same character values. It
requires the geometric differential in the charts to keep toral coordinates
and extend the root coordinates by zero, the operation `insertRoots`.
`Chart.Coordinates.Restricts` records the corresponding identity for
rational coordinates, the two pullback identities for the ordinary and
strict Lie lattices, and the extension by zero of leading terms. These
conditions concern the given embeddings. This module defines them without
asserting existence of the smaller chart.

## Origin

The definitions isolate the common-torus case of the split filtration in
Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§2.3. For a Levi or a toral centralizer, restricting to the surviving
weights keeps every toral direction and precisely those root lines. The
bounds and the leading coefficients at retained roots therefore use the
same cuts. This is the coordinate compatibility relevant to Levi and
centralizer descent in `waldspurger-2009-changement-integrales-ponderees`,
§§4.1 and 6.1.
