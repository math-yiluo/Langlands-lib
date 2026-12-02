# Cohomology dimensions of a distinguished triangle of vector-space complexes

The dimension argument in Laumon (1987), (2.3.2), printed pp. 159–160, uses the
long exact cohomology sequence of the specialization triangle. The same argument
applies to any distinguished triangle of complexes of vector spaces over a field.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`DerivedCategory.finite_homology_obj₃_of_distTriang` proves finiteness of the
cohomology of the third vertex from finiteness for the first two. Exactness
identifies the kernel of the connecting map with the image of the preceding
map. Restricting the target of the connecting map to its image gives a
surjection onto a subspace of a finite-dimensional space, so
`Module.Finite.of_exact` applies.

`DerivedCategory.moduleEulerCharacteristic_of_distTriang` applies
`finsum_negOnePow_finrank_of_exact` from `WeilCompactEuler` to the long exact
sequence. The support hypotheses ensure that the alternating sums have only
finitely many nonzero terms. `moduleEulerCharacteristic_of_concentrated`
reduces the sum to its degree `d` term when all other cohomology objects are zero.
