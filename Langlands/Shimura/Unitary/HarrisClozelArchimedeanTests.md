# The real-place tests of a Harris coefficient system

The matrix model is defined for all ranks \(n\in\mathbb N\). For \(n\geq 1\) the
distinguished factor is \(U(n-1,1)\) with \(K_1=U(n-1)\times U(1)\). This factor
is noncompact for \(n\geq 2\). At \(n=0\) the groups are trivial.

The local pairs are those in Clozel's *Représentations galoisiennes associées
aux représentations automorphes autoduales de GL(n)* (1991), §3, particularly
Proposition 3.6 and Lemma 3.10. Their properties enter through
`HarrisClozelRealPlaceInputs`. The assembly uses the matrix coordinates of one
Harris coefficient system.

`exists_harrisClozelArchimedeanTests` takes an irreducible finite-dimensional
coefficient system with a strictly decreasing highest weight at every
coordinate. It chooses an irreducible subrepresentation of the restriction to
the compact complement. It applies the distinguished-place input to the
multiplicity space of this compact type. It expresses the compact type as a
tensor product of irreducibles, then uses the differential and highest weight of
each tensor factor to apply the definite-place input. The compact support and
matrix smoothness in the local inputs give compactly supported continuous maps.

`HarrisClozelArchimedeanTests.unitaryTest_apply_product` identifies the real
unitary test with the product of the distinguished-place test and the definite
characters divided by the volumes of their groups. Each character with this
normalization is associated to the chosen twisted test at its coordinate.

`HarrisClozelArchimedeanTests.exists_nontrivial_cohomology_of_hasTrace` applies
to a continuous, topologically irreducible unitary representation equipped with
a differentiated action on its compact-finite vectors. It moves the compact
volume from the test to the measure and applies the coefficient product
cohomology theorem. A nonzero trace gives nonzero relative cohomology with the
original coefficient system in a degree at most \(2(n-1)\).
