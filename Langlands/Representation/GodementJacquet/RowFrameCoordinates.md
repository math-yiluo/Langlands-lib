# Coordinates on the open set of full-rank lower row frames

`trailingBlockRows` projects a square matrix of size \(a+b\) to its bottom \(b\) rows. `RowFrameCoordinatesFor` gives two descriptions at a rectangle with invertible row Gram matrix. Locally the rectangle admits a smooth completion to an invertible matrix. It can also be expressed as the trailing rows of a unitary matrix times an invertible change of basis acting on the left.

For the local section, the invertible Gram matrix gives linearly independent rows, which extend to a basis. Keep the extra rows from this completion fixed and vary the trailing rows. Invertibility is open, and the map that attaches fixed rows is affine. For the unitary description, factor the completed square matrix as an invertible upper triangular matrix times a unitary matrix. In its last rows, only the trailing diagonal block of the upper triangular factor contributes. That block is invertible because its diagonal entries are nonzero.

These facts give local coordinates for functions of a lower row frame and the transitivity needed to average a cutoff along changes of row basis.
