# A compact open level for the ordinary tests

Let $Q$ be the spherical projection on the full canonical quotient, $T$ the integrated finite test product at $V$, and $A$ the integrated archimedean action. For an open subgroup $U$ of the finite adelic group, `kpAmbientLevelProjection` is the orthogonal projection $L_U$ onto the vectors fixed by $U$.

For every such $T$, `exists_kpAmbientTestProduct_level` gives a compact open $U$ with $L_U TQ = TQ$. Indeed, the left levels of the individual tests give open subgroups fixing the image at the places of $V$. At all other places, translations commute with $T$ and the image of $Q$ is spherical. The joint level of `KPLinearJointLevel` combines these local invariances by continuity. It is closed in the compact standard integral subgroup.

Translations at the places of $V$ and their inverses preserve the spherical space because they commute with the defining actions at the other places and infinity. Unitarity gives commutation with $Q$. Integration then shows $T$ commutes with $Q$, and integration of the archimedean action gives commutation with $A(\psi)$ for every smooth compact kernel $\psi$. Thus `kpAmbientTest_eq` writes the ordinary operator, with $\psi$ the correlation of the input kernel, as

$$TQ A(\psi) Q = Q A(\psi) TQ.$$

This order allows insertion of $L_U$ immediately after $A(\psi)$ in the product. It reduces the choice of finite factor in the middle to an orthogonal projection at compact open level.
