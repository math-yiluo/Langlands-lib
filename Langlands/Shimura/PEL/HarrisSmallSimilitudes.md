# Similitude points on a small presentation

Base change of the rational algebra equivalence gives `rationalTensorEquiv`.
The involution equation on the underlying algebras extends to this map by
additivity and the formula for the involution on pure tensors.
`rationalSimilitudesEquiv` and `pointEquiv` apply `similitudesEquiv` to the
original rational algebras and to their scalar extensions. The isomorphism
preserves the multiplier and commutes with the rational diagonal maps and
changes of the test algebra, including the inclusion of real points in complex
points and finite adelic specializations.

`pointHomeomorph` uses `pointsHomeomorphOfEquiv` for the canonical topologies on
the real and finite adelic points. `normOneHomeomorph` restricts it to the real
slice with multiplier of absolute value one. The point map preserves the positive
scalar splitting because it preserves the multiplier and each real scalar point.

`realMatrixEquiv_apply` compares the assembled real matrix isomorphisms after
relabeling the real places by `realEmbeddingEquiv`. The evaluation formula for
pure tensors in `RealSplitting` reduces it to the formula for `realTensorEquiv`.
Restricting to the underlying algebra coordinates gives `pointMatrices_pointEquiv`.
