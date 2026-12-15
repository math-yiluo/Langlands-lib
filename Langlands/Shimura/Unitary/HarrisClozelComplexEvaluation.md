# Evaluation of the complex matrix coordinate

Let `F` be a totally complex field and `φ` an embedding into the complex numbers.
`complexEvaluation φ` takes the component at `complexPlaceOf φ` of an infinite adele
and applies the completion chart extending `φ`. Its target has the `F`-algebra structure
induced by `φ`.

`complexEvaluation_coordinate` evaluates the entries of `complexPlaceCoordinate`
at that place, with orientation `complexOrientationOf φ`. It recovers the matrix of
the original group element. `complexEvaluation_coordinate_ne` gives the identity
matrix when the underlying places differ. `complexCoefficientAt_embedding` identifies
the coefficient at this oriented place for `φ = Φ τ` with `clozelCoefficientWeight Φ wt τ`.

## Origin and proof

These are coordinate identities derived from `complexCompletionChart`,
`complexPlaceCoordinate` and `embeddingIndexOf`. In the mixed space description,
the inclusion puts a single matrix in one factor of the product. The completion
chart conjugates exactly when the chosen mixed space embedding differs from `φ`.
The same test determines both the initial conjugation of the matrix and the
Boolean index of the weight. Two conjugations cancel on every matrix entry and
either choice fixes the entries of the identity.
