# A single-block module of fixed exterior counts

`realDiagonalCountModule` puts a Harish-Chandra pair module on `realDiagonalCountSpace` for the real general linear group of the selected block. `realDiagonalCountModule_action` identifies its Lie action under the subspace inclusion with the ambient action through `realDiagonalAmbientDirection`.

Restrict the continuous action of the translation representation along the embedding of one factor into the Levi. The subspace is invariant by `realDiagonalCountSpace_action`. It is finite dimensional, so every vector is compact-finite and the representation is admissible. The smoothness theorem for compact-finite vectors then identifies the entire space with the Harish-Chandra space. Transport its pair module structure along this identification, as in `RealSegmentTranslationModule`.

For real directions, the matrix form of the complexified inclusion is `blockLieEmbedding`. The exponential curve of this matrix comes from the exponential curve of the one block via `expCurve_blockLieEmbedding`. Thus the derivative defining the Harish-Chandra action and `TranslationFrame.slope` give the same limit in the ambient space. Complex linearity extends the equality to every complexified direction.

`RealDiagonalTensorSpectrum` expresses the weight bound for every parameter whose character vanishes on the central annihilator of a single block tensored with a given coefficient module. `realDiagonalBlockTest_of_spectrum` deduces the block test assuming this bound for the modules of all counts. For each basis vector, take the module of its own counts and use the subspace inclusion.
