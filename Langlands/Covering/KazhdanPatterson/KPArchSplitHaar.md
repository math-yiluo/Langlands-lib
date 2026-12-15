# Diagonal and shear coordinates at infinity

For a real or complex scalar field in the `RCLike` model, let $H$ be the diagonal subgroup of $G=\mathrm{GL}_2$, $B$ the upper triangular subgroup and $K$ the unitary subgroup. Write $n(z)$ for the upper shear of parameter $z$.

`splitChart` is the homeomorphism $H\times F\to B$ given by $(t,z)\mapsto t n(z)$. For $b\in B$ the shear coordinate is $(b^{-1})_{00} b_{01}$, and multiplying on the right by the opposite shear recovers the diagonal. The product of diagonal Haar measure and additive Haar measure pushes forward to left Haar measure on $B$. Indeed, left multiplication by $s n(w)$ sends $t$ to $s t$ and translates $z$ by $(t^{-1})_{00} w t_{11}$. Measure preservation follows by the skew product lemma. The homeomorphism gives finiteness on compact sets and positivity on nonempty open sets.

`splitHaar` gives a positive finite constant $c$ such that any left Haar measure on $G$ is the image of $c\,dz\,dk\,dt$ by $((z,k),t)\mapsto t(n(z)k)$. This is an internal specialization of `CompactFactorization.exists_pos_eq_smul_map_mul_prod` to $G=BK$. The factorization follows from `project_decomposition` after restoring the central scale. Compactness follows by realizing $K$ as the continuous image of the matrix unitary group. A permutation of the three measures places the diagonal coordinate last for integration over its fibers.
