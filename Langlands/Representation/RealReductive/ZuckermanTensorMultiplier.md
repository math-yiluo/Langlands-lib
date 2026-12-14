# Multipliers on representative functions

Let $E$ be a finite-dimensional $(\mathfrak g,K)$-module and let $T:E\to\operatorname{Hom}(V,W)$ be linear. The internal construction `tensorMultiplier` sends $x\in E$ and a representative function $f$ to
$$k\longmapsto T(kx)f(k).$$
If $f$ is a coefficient of $F$, this is a coefficient of $E\otimes F$. To use the universe chosen for representative functions, the construction transports the compact action of $E$ to a coordinate space using a finite basis. The formula `leftLie_tensorMultiplier_apply` for left differentiation follows by expanding the tensor Lie action on the coefficient. The term differentiating $kx$ has a minus sign from inverse left translation.

For $T(x)v=v\otimes x$, the resulting `tensorInsert` has coordinate projections `tensorExtract` obtained from the finite dual by contraction. At $k$ a dual vector $\phi$ acts as $\phi\circ k^{-1}$, so extraction after insertion multiplies by $\phi(x)$. Conversely `sum_tensorInsert_extract` recovers the original function by summing insertions of basis vectors after extraction by their dual coordinates. The proof reduces pointwise to pure tensors and uses the basis expansion of $k^{-1}x$. These identities provide the coefficient decomposition for the Zuckerman tensor identity.
