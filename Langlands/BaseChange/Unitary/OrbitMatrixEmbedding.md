# Matrix coordinates over the multiplier orbits

`OrbitCoordinates` records a reindexing of the coefficient fields, a product description of the multiplier ring and identifications of the tensor coefficient rings. These identifications must carry the scalar embeddings and the partner conjugations to those in the given similitude model. The partner condition uses a family of original coefficients so that it can compare conjugations without transporting individual entries along equalities of indices.

The construction comes from the supported matrix algebras of `IntegralBlockOrbit`. The homomorphism `matrix` forgets the support condition, applies each coefficient isomorphism entrywise and reindexes the product. Evaluation recovers every input entry by the inverse coefficient isomorphism, proving injectivity. On scalar matrices it gives the original scalar action by compatibility with the scalar embeddings.

The image consists precisely of matrices zero outside the assigned diagonal blocks. One direction reads the support condition on the input. Conversely, applying the inverse coefficient isomorphisms preserves the required zeros and gives a preimage in the product of supported algebras.
