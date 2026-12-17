# The topology of Galois-fixed points

Let $G$ be an affine group over a field $k$ and $L/k$ a Galois extension, possibly infinite. Give both fields topologies such that $k$ carries the subspace topology from $L$. Then `GaloisPoint.rationalFixedHomeomorph` identifies $G(k)$ as a topological space and group with the subgroup of $G(L)$ fixed by $\operatorname{Gal}(L/k)$. The topology on $G(k)$ is `rationalPointTopology` and that on $G(L)$ is given by regular-function evaluation.

The embedding assertion `isEmbedding_extend` works for any field extension with the stated topology condition. Evaluate all regular functions on both sides. The map between the resulting products is the coordinatewise field inclusion, which induces the product topology on its source. Evaluation commutes with this map and embeds both point spaces. Hence scalar extension embeds the base point space. Compose the homeomorphism from rational points to coefficient points with `algebraicFixedEquiv` and use the subspace topology on its image.

This is a topological supplement to affine Galois descent. In the setting of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.6.2 and 1.7, it connects the fixed points used for rational conjugacy to the topology used to normalize Haar measures. The proof uses no finiteness of the degree of the separable closure.
