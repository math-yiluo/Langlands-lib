# The genus inequalities and their equality case on the special fibre

Reduction identifies the topological irreducible components of the
closed fibre with those of the reduced closed fibre. Each reduced
component immersion factors through the reduction. Additivity of
geometric genus therefore gives the sum of the component geometric
genera. If all the reduced components are smooth and the fibre is
reduced, the finite coproduct of the components is smooth over the
residue field and maps properly and schematically dominantly to the
fibre. Geometric reducedness descends along this map.

A rational point on a component of constant-field degree one is
also rational over the constants, since the base factor in the
component's affine Stein factorization is an isomorphism. The local
ring at that point stays the same under this identification.

The reduced Euler formula and the component genus comparison give
the lower bound by the sum of the cycle rank and the geometric genus.
At equality every component has equality in the genus comparison
and in its preceding intersection sum. Equality in the upper bound
has already made all the multiplicities one.

An inseparable constant field would have degree greater than one
and component genus zero. The component with such a field that is
last in the rooted order has no later neighbour. An equal-degree
intersection with such a neighbour would embed its constants in
the neighbour's separable constants. Its unique earlier
intersection then has degree its constant-field degree, and the
intersection row makes it a forbidden exceptional component.
Each component has separable constants. The root has its regular
rational point, and each other component has a regular rational
point over its constants from an equal-degree earlier intersection.
The sharp component comparison makes them all smooth.

These comparisons apply the component arguments of the Stacks
Project, *Semistable Reduction*, version ed88ff78, Lemmas 11.7,
11.9 and 11.10. [Lemma 11.9](https://stacks.math.columbia.edu/tag/0CEA)

`regularModelClosedFibreGenusBounds_of_componentComparisons` carries out this
argument from the component comparison `CurveGeometricGenusComponentsStatement`.
`regularModelClosedFibreGenusBounds` proves
`RegularModelClosedFibreGenusBoundsStatement` by supplying that comparison from
`curveGeometricGenusComponents`.
