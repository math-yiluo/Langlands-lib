# Strict bounds for proper initial block products

For an embedding into normalized induction, Frobenius reciprocity gives a nonzero map from the normalized Jacquet module to the block tensor product. Write $Q$ for its composite with projection to the Jacquet module and choose $x$ with $Qx\ne0$.

For each nonempty proper prefix of blocks, let $S$ be the corresponding set of coordinates. The block scalar $g$ with the uniformizer on $S$ and ones elsewhere is weakly contracting. The block modulus calculation, adapted from `ProductLeviNecessityTest`, gives $\delta_P(g)=q^{-|S||S^c|}$. If $z$ is the product of the prefix characters at the uniformizer, then

$$Q(\pi(g^m)x)=(\sqrt{\delta_P(g)}\,z)^m Qx.$$

In `strict_cut` choose a linear functional $\phi$ nonzero on $Qx$ and precompose $\phi Q$ with averaging over a compact open integral subgroup fixing $x$ and admitting all block factorizations. This makes the functional smooth. The compression identity on Jacquet classes preserves the displayed formula after applying the functional, since each $g^m$ is weakly contracting. The lower bound `strict_of_coefficient` then forces $|z|<1$ by square-integrability modulo the center.

For distinct endpoints `endpoint_order` uses the prefix of length one and the prefix omitting only the last block. The full product has norm one by `norm_total`. Consequently the first character has norm below one and the last has norm above one. Taking logarithms and dividing by the positive block sizes proves `condition_of_square`.
