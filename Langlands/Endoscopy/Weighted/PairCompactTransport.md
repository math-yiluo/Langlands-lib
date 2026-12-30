# Compact stabilizers after toral diagonalization

The translation count in Halleck-Dubé, Lemma 16.21, pp. 159–160, involves
working modulo the compact part of a rational centralizer. This module
derives an integrality property for that operation in the coordinates of
`PairPositions`.

For a field extension \(E/F\), `RationalLie.pointInChart d` sends a
rational point \(a\) to \(d a_E d^{-1}\). If two choices of field and
element give the same element over the separable closure, the maps agree
there by functoriality of extension (`pointInChart_tower`).

Suppose \(g\) over the inertia fixed field diagonalizes a rational Lie
element \(x\) to a regular toral point. Given a toral model, `chart_compact`
shows that every compact subgroup of the rational stabilizer of \(x\)
has integral image under `pointInChart g`. The assertion concerns the
image in these coordinates and requires no integrality of \(g\).

Choose a finite unramified stage that splits the pinned torus and carries
a lift of \(g\). Extension and conjugation carry the compact subgroup
continuously into the stabilizer of the diagonalized vector. Regularity
identifies its centralizer with the split maximal torus, so
`SplitToralTarget.compact_le_integral` applies to that image and the
base-changed torus model. The tower comparison transfers the resulting
integrality to the inertia fixed field. Finally `change_diagonalizes`
checks the hypothesis for each rational class by extending the equality
of the two Lie algebra images defining its change of coordinates.
