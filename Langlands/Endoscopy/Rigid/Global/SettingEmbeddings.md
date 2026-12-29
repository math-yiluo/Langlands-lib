# Place embeddings from geometric localization

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §§3.3 and 4.2, uses chosen extensions of places and the corresponding decomposition maps. This comparison recovers those choices from the global endoscopic `Setting` so that the rigid gerbe and the local Weil projections use the same restrictions.

`ClosureMap.fieldEmbedding` applies the inverse of the affine spectrum correspondence on morphisms to the given arrow of geometric points. The triangle over the base makes the resulting ring homomorphism an algebra homomorphism. Faithfulness on affine schemes turns the commutative square for the Galois arrows into the pointwise equivariance of this embedding in `closureEmbedding_commutes`.

`settingEmbeddings` collects the field maps at the infinite and finite completions. `settingProjection` uses the given local Weil projection at each place, retaining its dense image. The characterization of restriction along an embedding and the projection identity in the setting prove `settingProjection_commutes`.
