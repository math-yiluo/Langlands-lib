# Similitude groups under a change of coordinates

`SimilitudeCoordinateEquiv` identifies the multiplier rings and coefficient products of two standard models by topological ring isomorphisms. The coefficient isomorphism respects conjugation and scalars. Its components are topological field isomorphisms after a bijection of index sets.

The matrix equivalence applies the coefficient map to each entry. Compatibility with the adjoint follows from `SimilitudeModel.map_adjoint`. The scalar matrix identity and the two continuity statements permit the use of `similitudesHomeomorphOfRingEquivs`. This gives the topological group isomorphism `group`, with the specified maps on matrix units and multipliers.

The characteristic polynomial commutes with the component maps, which preserve and reflect separability. The equivalence on ambient units carries conjugators in both directions. These observations give `regular` and `stable`.

`mem_T` and `mem_N` follow by transporting the zero and one entries defining diagonal and upper unitriangular matrices. Each component map identifies the integer rings. Applying this to a matrix and its inverse gives `mem_K` in positive rank for Hausdorff topological multiplier rings.

These are coordinate consequences of `UnramifiedSimilitude`, `SimilitudeRegularCentralizers` and `SimilitudeSatake` in the base change setting of Kottwitz (1986), §4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285.
