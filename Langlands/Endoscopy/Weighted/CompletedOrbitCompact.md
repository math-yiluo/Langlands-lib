# The compact subgroup in the completed chart

Let $Y$ be the ambient base vector of a local Lie family at a regular parameter. Write $i:T\to G$ for the inclusion of its full centralizer, a maximal torus, and $L$ for the completion of the maximal unramified extension of $F$. The subgroup `completedCompact` of $T_L(L)$ is the image by scalar extension of

$$
T(F)^1=\{t\in T(F)\mid |\chi(t)|=1\text{ for every rational character }\chi\}.
$$

The completed chart uses this subgroup for the standard compact normalization. In fact, equivariance of $i_L$ for coefficient automorphisms and injectivity on points reduce Frobenius fixedness to that in the torus. Completed point descent identifies the resulting fixed subgroup with the image of $T(F)$.

For the compact comparison, `compact_from_range` considers any realization of the fixed centralizer with its induced topology. A compact subgroup maps to a compact subgroup in the ambient group and is therefore contained in the compact transported from a rational class. Conversely the transported compact pulls back to a compact subgroup under the topological embedding with the prescribed image. Maximality on both sides proves equality. For $T(F)$ the required embedding is the composite of the closed embedding induced by $i$ and scalar extension on $G(F)$. The compactness and maximality of $T(F)^1$ follow from `reductionHaar`.

With standard measures, `completed_volume` thus expresses the quotient volume of each integral cell as the index in `completedCompact` of the stabilizer of its geometric representative, using the geometric label formula of `LocalOrbitLabels`.
