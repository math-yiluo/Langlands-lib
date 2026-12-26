# Proof for the rational even orthogonal form

`evenOrbit` uses invertibility and symmetry of the rational Gram matrix from
`EvenLowerRank.gram_unit` and `EvenLowerRank.gram_symm`. The group consists
exactly of the determinant-one isometries, so both inclusions required by
the matrix criteria follow from its definition. The Lie equation and
conjugation action are also the defining equations. Apply
`matrixStabilizerUnimodular` to every Lie element and `matrixModulus` under
the nilpotence hypothesis.
