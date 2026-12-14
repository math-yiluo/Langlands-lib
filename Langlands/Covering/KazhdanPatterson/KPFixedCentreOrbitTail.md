# Projection of a quotient with compact tail representatives

Consider a topological group $G$ with a subgroup $A$ and continuous homomorphisms $E_i:G\to L_i$ to finitely many topological groups carrying $A$ into $H_i\subseteq L_i$. Then `kpOrbitCoordinates` sends a class in $A\backslash G$ to the tuple of classes in the $H_i\backslash L_i$.

For a continuous homomorphism $s:\prod_i L_i\to G$ and $B\subseteq G$, `kpOrbitTail` consists of classes represented by $s(g)b$ with $b\in B$. Here $B$ is intended to account for the places outside the finite product. For compact $B$, closed $A$ and locally compact second countable $L_i$, `measurableSet_kpOrbitTail` proves Borel measurability by writing the set as the continuous image of a $\sigma$-compact space.

`hasKPOrbitProjection_tail` derives the projection criterion for the restriction of any right-invariant quotient measure finite on compact sets. Assume that each $H_i$ is closed and that

* $s$ carries $\prod_i H_i$ into $A$,
* $E_i(s(g))g_i^{-1}$ is central in $L_i$ and belongs to $H_i$,
* $B$ is compact, each $E_i(B)$ lies in $H_i$, and its elements $b\in B$ commute with $s(g)$ for all $g$.

The central factors allow the change in coordinates produced by removing the split scalar in a determinant norm normalization. They disappear in the quotient, so right translation by $s(g)$ lifts the translation by $g$. Commutation preserves the restriction under these translations. For a compact set of tuples of cosets, lift each coordinate projection to a compact set of representatives by `leftQuotient_exists_isCompact_image`. Any class in the restricted inverse image has a representative $s(y)b$ with $y$ in the product of those compact sets, since changing a coordinate representative only multiplies on the left by an element of $A$ after insertion. The resulting compact bound proves finiteness. This supplies the hypothesis of `HasKPOrbitProjection.factor` for the common scalar in orbital integral comparisons.
