# A dual model from a pinned representation

Let $R$ be a `PinnedRepresentation` of the pinned complex dual of $H$ with matrix image equal to the dual subgroup of $L$. The maps `PinnedRepresentation.embed` compose the intrinsic torus maps `pointEmbed` with the rational matrix homomorphism of $R$.

Closedness of the representation gives injectivity on points. It follows that the torus embeddings are injective, and the image equality puts their ranges in the dual subgroup. The simultaneous diagonalization comes from `pointEmbed_diagonal`. To identify the centralizer, lift an element of the dual subgroup to a point and reflect the commutation equations by injectivity. Then `pointEmbed_centralizer` gives membership in the torus. The reverse inclusion follows from commutativity. For the root condition, `isDualRoot_iff` identifies the matrix roots with the intrinsic weights and `pointEmbed_coroots` identifies the latter with the coroots of the geometric pinning.

For each Galois element multiply its implementing lift on the left by the matrix of the point in `pointEmbed_galois`. This product still belongs to the required fibre since the multiplier lies in the dual subgroup. Conjugation by the product implements exactly the transported torus action. These results give `isDual`.

The equivalence `compare` follows from `pointEmbed_compare` by taking matrices in one direction and lifting the matrix conjugator and reflecting its equations in the other. All these properties use only individual lifts. The definition `dualModel` combines them with the closedness, continuous homomorphic section, algebraicity and reductivity hypotheses of `DualModel`.
