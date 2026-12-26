# Iwasawa factorization on a central height domain

For the induction on central height groups in Arthur, *A stable trace formula I*, §1, pp. 13–14 and §2, pp. 30–34, the compact group for the normalized average can be built from local choices. Fix a rational parabolic giving the specified Levi embedding and suppose that, at each place $v$ of the chosen finite set $V$, there is a compact subgroup $K_v$ with $G(F_v)=P(F_v)K_v$ on the indicated global component. `LocalIwasawa` records just these local data. Maximality or a good position condition is not required for this factorization argument.

The point maps `fromPlacePoints` carry the compact factors to the local components. `fromPlace_image` uses naturality of change of coefficients to do the same for the parabolic factor. Choosing the two factors at each place and applying these maps proves `factor_product`. The product subgroup is compact by continuity and compactness of products.

Every local character norm is one on a compact subgroup. The one-place norm formula therefore gives zero logarithm, so the product compact has trivial height. When $V$ includes all infinite places, the identification of the indexed height domain with the inverse image of the central height space shows that this whole compact belongs to the domain. Its realization there is compact by the closed embedding of the domain. For an element $x$ of the domain, write $x=pk$ in the full product. Then $p=xk^{-1}$ is still in the domain. This proves `iwasawa` on the group used for induction.

`integrationOfLocal` assembles the local compact groups for each source component, retaining the given scale of the radical Haar measure. It does not prove the local Iwasawa theorem or the constant term identity for these choices.
