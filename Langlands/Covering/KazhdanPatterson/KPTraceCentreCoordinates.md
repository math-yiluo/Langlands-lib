# Central coordinates on restricted product quotients

Let $q$ be a surjective homomorphism from a restricted product of groups $G_i$ with levels $K_i$ to a group $H$. Assume the restriction of $q$ to each single factor is injective. Then `kpTrace_mem_center_iff` says that $q(x)$ belongs to the centre of $H$ exactly when every $x_i$ belongs to the centre of $G_i$.

Indeed, conjugating a family supported at $i$ by $x$ inserts the conjugate by $x_i$ at that same place. If $q(x)$ is central, injectivity on that factor makes this conjugation trivial. Conversely, coordinatewise commutation gives commutation with every element by surjectivity. For the cover map of `AdelicCocycle`, `coverMap_mem_center_iff` follows from `coverMap_surjective` and `localEmbedding_injective`.

The remaining constructions in `kpTraceCentreCoordinates` implement changes of variables for central integration. Given the centrality criterion, `lift` maps a restricted family of local central elements to the global centre. By `exists_lift` it reaches every central element when $q$ is surjective. For finite $S$, `insert` fills in a tuple at $S$ by the identity off $S$, and `translation` takes its image in the centre. The insertion factors through the product with the principal filter on the complement of $S$. Coordinatewise continuity there and continuity of the inclusion into the restricted product give continuity of the insertion. Hence `translation` is continuous for continuous $q$.

Finally `translate` computes inverse translation on a lift by dividing the coordinates in $S$ by the given tuple and retaining all others. This follows by the homomorphism property and commutation with the original central coordinates. No uniqueness of a lift is required.
