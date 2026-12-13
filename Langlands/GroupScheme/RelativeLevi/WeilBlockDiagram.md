# Block diagrams of split Weil restrictions

`BlockPointModel.Factors` records three product presentations with compatible maps and a single-multiplier block diagram in each factor. Its `diagram` applies `Diagram.product`, retaining the separate matrix block labels of each factor.

Let $K$ be finite projective over $k$ and $\Omega$ a $k$-algebra for which the set of $k$-algebra maps $K\to\Omega$ is finite and embedding evaluation is bijective. For affine groups locally of finite type over $K$, `AffineWeil.factorProjection` first splits the pullback of the Weil restriction and then takes a categorical projection. Naturality follows from `embeddingProductIsoOfBijective_naturality` and the projection equation for the product map.

`AffineWeil.blockFactors` takes diagrams on each base change along an embedding and constructs `Factors` on the pullbacks of the three Weil restrictions. The diagonal group uses the commutative Weil restriction. Each product bijection follows from the embedding product isomorphism, with the embeddings indexed by an equivalent small type. The three comparison squares are instances of projection naturality.
