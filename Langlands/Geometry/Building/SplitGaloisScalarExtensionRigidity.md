# Rigidity of scalar extension to a split apartment

`IntegerValuationBuildingData.eq_of_galoisFixed_scalarExtension` compares two
equivariant maps from a reduced building over \(k\) to a reduced building over
a Galois extension \(E/k\). The source split torus is the largest split
subtorus of \(T\), and the base change of \(T\) defines the specified split
target apartment. Each map sends the source apartment into the Galois-fixed
part of the target apartment with the same positively scaled cocharacter
direction. Under these hypotheses the maps agree on the reduced building.

The proof uses the split target comparison from Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §7.9.2, as implemented in
`SplitGaloisExtension`. Its affine map from the source apartment has the
entire fixed apartment as its image by `range_splitApartmentExtension`. This
range result works for arbitrary Galois extensions and identifies the two
apartment maps up to a source translation.

Equivariance and injectivity of the split chart imply that the translation
is fixed by the linear action of the source normalizer.
`RelativeRootReflectionData.ofOppositeFactorPairs` supplies the relative
reflections, and `eq_zero_of_forall_translationAction_eq` eliminates the
translation in the quotient by the root annihilator. Every point of the
reduced building is a rational-point translate of a chart point, so
equivariance gives equality everywhere.
