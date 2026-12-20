# Simultaneous transfer from individual weighted facet integrals

`LocalPairedTransferStatement` gives a sufficient local comparison for the
nonstandard identity of `PairedRegularIdentity`. The two fields use a common
finite field $k$ for their labels and a common quotient action. The Levi pair,
the toral units, the two parameter equivalences induced by the isogeny and the
matching of centralizer measures are those of the two `PairedLieEvaluation`s.
Assume the characteristic of $k$ exceeds `pairedPrimeBound` for this isogeny.

`LocalInducedModels` requires each of the two groups separately to use the
same induced diagram in both fields. The unit family at every occurring node
comes from a `LocalLieFamily` in each field. They use one real cocharacter
frame at that node, integral data, standard compact measures, quasi-split
Levis and the stated Weyl unit centralizer property. The identifications of
the stabilizers with a common torus at a given parameter are part of the
realizations of the diagram. The condition does not identify ordinary
classes between the two different groups of the nonstandard pair.

The local inputs are `WeightedFacetIndependenceStatement` for the relevant
universes of each datum, and `GeometricLie.OrdinaryKernelStatement` and
`ToralIntegralStatement` for each field. These concern the integral of an
individual class with common lift at the hyperspecial facet, the class
parametrization and support on the model Lie lattice. They are hypotheses.

The conclusion includes simultaneous matching of the parameter graphs,
ordinary comparisons and geometric support on the towers. Along each integral
match the two stable values in the second field are obtained from those in
the first by a single positive multiplier. The integral identity over either
field implies the full regular identity over the other. In particular the two
full regular identities are equivalent, with the same fixed-lattice coefficient
multiplying the second group.

This reduction combines the trivial-character instance of the ordinary class
comparison with `InducedLieTowerStatement` on the proper elliptic recursion,
then applies `PairedTransferStatement`. It leaves the construction of the
local models and the three kinds of local input separate from the simultaneous
change of field.
