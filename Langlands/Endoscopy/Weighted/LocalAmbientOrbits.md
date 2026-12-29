# The ambient stable class of the local family

Let $U$ be a local Lie family for $i:M\to G$ and $b$ a regular parameter. The rational ambient base `ambientBaseVector` is $Y=di(U.y(b))$. The theorem `ambientBase_representatives` says that the points used in the family's weighted integral meet each $G(F)$-orbit of rational vectors in $G(F^{\mathrm{sep}})Y$ exactly once. The transporter in `ambientBase_transport` sends $Y$ to the specified point over $F^{\mathrm{sep}}$.

To prove this, lift $b$ to a toral vector and use the pinned representative to diagonalize $U.y(b)$. Regularity for the ambient root datum gives `Diagonalizes.ambient`, so the full scheme centralizer of $Y$ is a maximal torus. This proves `ambientBase_toral`.

Choose the cocharacter of the first rational parabolic chart. Its centralizer is $M$. The general lemma `GeometricLie.toralCentralizer_le` applies the Lie criterion for invariance under a torus to $Y\in di(\mathfrak m)$. Thus the cocharacter factors through the full centralizer of $Y$. Since this centralizer is commutative, it centralizes the cocharacter, proving `ambientBase_centralizer` on all test schemes. Evaluating at the separable closure gives the stabilizer hypothesis of `GeometricLie.ambientRepresentatives`. Applying that result to the family's own Levi representatives proves the assertion.
