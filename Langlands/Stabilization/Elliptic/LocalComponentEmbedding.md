# Local components and changes of embedding

The localization formula uses any family of embeddings of the global algebraic closure into the local algebraic closures. The graph for the adelic construction uses fixed embeddings. `isLocalComponent_embedding` compares the two descriptions at the level of cohomology.

Write $j$ for one embedding and $j\tau$ for another. Such a $\tau$ exists by normality. If $b$ is the adelic cocycle, let $a$ be the local image of $b(\tau)$ using $j$. Conjugation of the decomposition homomorphism and the cocycle equation for $b$ identify the new local cocycle as

$$
\sigma\longmapsto a^{-1}w(\sigma)\,\sigma(a),
$$

where $w$ is the old one. The two identities for `localPoint` used here follow by comparing the projections on the factors of the tensor product. The new cocycle is locally constant by continuity of the decomposition homomorphism. The displayed formula witnesses equality in first cohomology.

`isLocalComponent_of_geometric` transports the geometric representative back through the equivariant point equivalence. Applying the change of embedding to these representatives at every finite and real place gives `graph_of_assembled` by `graph_of_projection`. The global reduction is supplied by the same `IsAssembled` witness.
