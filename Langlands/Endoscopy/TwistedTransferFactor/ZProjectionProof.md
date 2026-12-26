# Descent of restriction from the new centre

`zProjection` proves [ZProjectionStatement](ZProjection.md). Write $j$ for the embedding of the new centre, $i$ for the old dual group inclusion and $r$ for restriction to $\pi_1(Z_1)$.

## Intersection and descent

The map $(x,h)\mapsto j(x)i(h)$ is a homomorphism because $j(x)$ commutes with $i(h)$, and surjectivity is the generation property of the realization. If $j(x)=i(h)$ then injectivity of $i$ shows that $h$ commutes with every element of the old dual group. Its centre is the image of the old centre coordinates. Compatibility of the two embeddings and [exactness on the centres](ZCentreExactProof.md) give

$$
  j(x)\in\operatorname{im} i\quad\Longleftrightarrow\quad r(x)=1.
$$

Consequently the map $(x,h)\mapsto r(x)$ kills the kernel of the surjection. In `projection_exists` it descends to a homomorphism. The same equivalence computes the kernel of the descended map, and generation gives uniqueness.

## Topology

`matrixClosed` identifies the matrix coordinate of the target kernel as a closed embedding into the complex general linear group. Embedding the latter into a product of matrix spaces by adjoining the inverse shows that the kernel is locally compact, Hausdorff and sigma compact. The two factors of the generation map are closed subgroups up to homeomorphism, so their product is sigma compact. The open mapping theorem for topological groups makes the continuous surjection a quotient map (`generateQuotient`).

The composite of the descended homomorphism with this quotient map is restriction after projection to the first factor. It is continuous, open and surjective by the corresponding properties of $r$. The quotient property gives continuity downstairs, and taking the inverse image of an open set under the generation map gives openness downstairs as well.
