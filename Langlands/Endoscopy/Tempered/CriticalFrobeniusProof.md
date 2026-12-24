# Localizing the standard matrices at a joint Hecke label

`criticalFrobenius` first computes the characteristic polynomial in `TriangularBlocks` by invariance under conjugation and reindexing and two applications of the upper triangular block formula.

At a place with a chart, the equation over Weil and the pullback condition put the transported matrix over Frobenius in the local endoscopic subgroup. Its inclusion in the ambient group and semisimplicity give the ambient lift. The auxiliary embedding preserves the Weil coordinate. The spherical character of the specified auxiliary lift agrees with that of the source family by the joint Satake identity, so injectivity identifies the source orbit. Applying the matrix transport to the inertia-degree power identifies the two standard submatrices entry by entry. The polynomial computation therefore gives `BlockMatch`.

The transfer criterion gives the class identity and, with the radius hypothesis, membership of the label in the joint fibre. Each ordinary part belongs to the simple fibre by using the same level and label as witnesses in `HeckeDiscrete.parts`.
