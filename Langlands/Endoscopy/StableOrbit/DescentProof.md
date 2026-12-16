# Descent pairs and stabilizer cohomology

`Langlands.Endoscopy.StableOrbit.descent` proves `DescentStatement`. This is the cocycle calculation for Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.5.2, pp. 14–15. It concerns pairs in a single geometric orbit, with a fixed base point $x$ and stabilizer $I$. Identifying geometric torsors with such cocycles is a separate question.

For a locally constant $I$-cocycle $z$, `atBase` puts its image in $G$ at the point $x$. By `atBase_eq`, two such pairs have the same class exactly when the two cocycles are cohomologous in $I$. Indeed, a change of trivialization preserving $x$ lies in $I$, and every change in $I$ preserves $x$. Choosing a locally constant representative of each class thus gives an injective map $F$ from stabilizer cohomology to classes of pairs.

Given a pair $(p,y)$ and any $g$ with $gx=y$, `moveToBase` changes the trivialization by $g$. The relation $p_\sigma\sigma(y)=y$ shows that
$$
z_\sigma=g^{-1}p_\sigma\sigma(g)
$$
fixes $x$. The cocycle identity for $p$ gives that for $z$ by cancellation. The formula in $G$ is locally constant by local constancy of $p$ and of $\sigma\mapsto\sigma(g)$. Injectivity of $I\hookrightarrow G$ gives local constancy in $I$ as well. The resulting pair at $x$ represents the given class, proving surjectivity of $F$.

The desired equivalence is the inverse of $F$. On pairs at $x$ forgetting the point is induced by $I\hookrightarrow G$, so this compatibility holds on every class. The calculation with $g$ gives the representative for the inverse for every choice of transporter. Setting $p_\sigma=1$ recovers $g^{-1}\sigma(g)$ as in §1.5.1.
