# Dimension of the closed support

Let $K$ be a bounded constructible complex with condensed $\overline{\mathbf Q}_\ell$ coefficients on a scheme of finite type over a field. `SupportDimensionStatement` says that the points where some ordinary cohomology stalk is nonzero form a constructible subset. If ordinary cohomology vanishes below $b$ and `le ℓ X n K` holds, then
$$
\dim\operatorname{closedSupport}(K)\le \max(n-b,0).
$$
The maximum reflects the use of `Int.toNat` in the bound. The result allows arbitrary fields and does not require a separated structure map.

This is a consequence of the geometric stalk description in `Basic` and the constructibility theorem `AlgebraicGeometry.ProEtale.CondensedRing.isConstructible_complexStalkZeroLocus` in WeilConjectures. Each point of the nonzero locus has a nonzero stalk in some degree $i\ge b$, so its closure has dimension at most $n-i$. Constructibility ensures that points added by closure are specializations of points of the locus. This last step is needed to bound the dimension of the entire closed support.
