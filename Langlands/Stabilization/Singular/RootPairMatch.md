# Endoscopic torus matches from geometric root and coroot pairs

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§3.1, 5.6 and 7.4–7.5, uses a maximal torus common to the two groups and the root subsystem selected by the endoscopic element. `RootPairMatchStatement` translates the comparison of pairs on this torus into the root-datum match used to detect ramification.

Let $F$ be a field of characteristic zero and $L$ its algebraic closure. Let $G$ be connected reductive, with Galois pinning data over $L$ and pinned torus $T_0$ as in `DiagramPinned` $M$. Fix a maximal torus $i:T\to G$, an element of $G(L)$ conjugating it to $T_0$ by $c:T_L\simeq (T_0)_L$, and `LieGeometricCoordinates` $A$ for $M,T$. The identification $a:Y_M\to X_*(T_L)$ of these coordinates satisfies $c\circ a(y)=y$ for every $y$. Let $s:X_*(T_L)\to\mathbb C^\times$ be Galois invariant and $H$ another connected reductive group over $F$.

`IsEndoscopicEmbedding` requires that $j:T\to H$ be a maximal torus embedding and that, on the geometric character and cocharacter lattices of $T$,
$$
 R(H,j)=\{(\alpha,\alpha^\vee)\in R(G,i)\mid s(\alpha^\vee)=1\}.
$$
Here $R$ is `GeometricRoot.pairs`, the set of root and coroot pairs from actual absolute root data of the indicated torus.

Under this condition there are Galois pinning data for $H$ over $L$ giving `HasEndoscopicTorusMatch A s`. In particular, the isomorphism of the selected root datum with that of $H$ is compatible on cocharacters with an isomorphism of tori defined over $F$. The hypothesis concerns the two embeddings, without a choice of based root datum on $H$.
