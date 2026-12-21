# Restriction of Lie charts to a root subsystem

`SubsystemStatement` starts with a realized transport and a closed
connected reductive subgroup of the local group. The hypotheses
`Chart.Subsystem` specify its geometric torus and its tangent image in
the given chart. The conclusion supplies a chart for the smaller root
set, an isomorphism to the given subgroup, and a transport on the
smaller set. All comparisons use that isomorphism followed by inclusion.

The three constituent statements separate the following assertions.

* `SubsystemChartStatement` gives compatibility of geometric torus
  points, character values and Lie coordinates, extending the root
  coefficients by zero outside the smaller set.
* `SubsystemTransportStatement` gives a realized restriction of the
  transport for **any** compatible chart. The weight action is unchanged
  and the root permutations, translations and leading units restrict.
* `SubsystemLatticeStatement` gives the comparison in arbitrary tame
  rational coordinates for the two charts. Both the weak and the strict
  inequalities pull back exactly, and leading terms extend by zero.

`subsystem_of_pieces` proves the implication from these three assertions
by applying the second and third to the chart supplied by the first.
`Transport.Restricts.unique` proves uniqueness of the smaller transport.
For the root permutations one compares the two images in the ambient
root set and uses subtype extensionality. The remaining fields agree
pointwise by the restriction equations. Thus two compatible charts on
different fields restricting the same table must use the same table
on the subsystem. This module does not prove the three assertions.

This formulation is derived from the split root inequalities in
Waldspurger, *Endoscopie et changement de caractéristique*, §2.3,
Lemmas 2.3.1–2.3.2, for the same-torus restrictions appearing in
*Changement de caractéristique pour les intégrales orbitales pondérées*,
§§4.1 and 6.1. It takes the subgroup as given.
