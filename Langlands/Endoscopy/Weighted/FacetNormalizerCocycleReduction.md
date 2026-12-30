# Transfer along a twisted comparison of normalizers

`facetNormalizerCocycle_of_comparison` derives `FacetNormalizerCocycleStatement` from `FacetNormalizerComparisonStatement`. This is an internal reduction using the cocycle law and the closed correspondence proved in `TameOperatorRelation`.

First, for a wild element $\rho$, evaluate the cocycle on $\rho\sigma=\sigma(\sigma^{-1}\rho\sigma)$. Wild triviality and stability of the tame field under the absolute Galois group show that $\rho$ fixes $c_\sigma$. Also, two realizers of the same operator differ on the right by a wild element, so the cocycle has the same value on them. Every projected value normalizes the chart torus in the direction required for membership in $M$. Indeed, the torus condition of `Realizes` for $\sigma^{-1}$ expresses each chart torus point as $\sigma$ applied to another, so the twisted stability assumption applies.

For each $\sigma'$ choose $\sigma$ on the first side realizing the same operator. Write $m_\sigma$ for $c_\sigma$ viewed in $M$. Define
$$c'_{\sigma'}=\phi(m_\sigma)b_{\sigma'}.$$
The preceding independence shows that any matching $\sigma$ gives this value. Local constancy of the first factor follows by descent along the closed correspondence. The second factor is locally constant by hypothesis. For a wild $\sigma'$ one can use the identity on the first side, and both factors are trivial.

For a second matched pair $\rho,\rho'$, the product $\sigma\rho$ matches $\sigma'\rho'$. The element $m_\sigma^{-1}m_{\sigma\rho}$ has underlying point $\sigma(c_\rho)$. Apply twisted equivariance to it, multiply on the left by $\phi(m_\sigma)$ and use the cocycle law for $b$. The result is the cocycle law for $c'$. Finally the comparison hypothesis for $m_\sigma$ and $\sigma'$ supplies both pairs of projected normalizer values.
