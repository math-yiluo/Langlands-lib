# Compact open lattices in a facet chart

In Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*,
§5.2, p. 1785, a finite test is pulled back by reduction on a Moy–Prasad
lattice and extended by zero to the Lie algebra. The resulting function
is locally constant with compact support. `Facet.LatticeTopologyStatement`
is the topological assertion needed for this construction in the rational
coordinates of `FacetReduction`.

Fix a chart with tame coordinates `f`, a rational position `v` and a
rational depth `d`. In the finite-dimensional topology on the rational Lie
algebra, both `f.lattice v d` and `f.strict v d` are open and compact.
The former imposes weak lower bounds on valuations, the latter strict
ones. The toral bound is \(d\) on each character and the bound on root
\(a\) is \(d-v(a)\). The valuation is the one specified by
`TameGrading.val_eq`.

For any tuple `z` of residues, the subset of the **ambient** Lie algebra
consisting of lattice elements with leading coefficient `z` is also open
and compact. This includes the empty fibre. By additivity and
`Chart.Coordinates.leading_zero_iff`, any nonempty fibre is a translate of
the strict lattice. The statement makes no assumption that the image of
reduction has already been identified with a particular finite grade.
