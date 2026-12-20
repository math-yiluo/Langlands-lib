# Dual groups and the canonical class of embeddings of a dual torus

`DualModelStatement` asserts that a connected reductive group $G$ over a number field $F$ has a matrix realization of the Galois form of the L-group, together with coherent embeddings of the duals of its maximal $F$-tori. The formulation spells out the dual group and canonical conjugacy class used in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Lemma 9.7, p. 396. The matrix conditions are internal coordinates for these objects. They use `Endoscopy.Generic.MatrixLGroup` with $W=\Gamma_F$.

`DualModel` requires a closed subgroup of $\mathrm{GL}_n(\mathbb C)\times\Gamma_F$ with a continuous homomorphic section over $\Gamma_F$. Its kernel $\widehat G$ is connected by the definition of `MatrixLGroup`. It is algebraic and has no nontrivial normal subgroup consisting of unipotent matrices. Only the outer action of the Galois group enters the conditions on tori.

For each maximal torus $T$ in the coordinates of `AlgebraicFundamentalGroup.Choice`, `TorusDualPoints` is $\operatorname{Hom}(X_*(T_{\bar F}),\mathbb C^\times)$. `IsDualEmbedding` requires an injective homomorphism $j_T$ into $\widehat G$ which is diagonal in some basis with weights in $X_*(T_{\bar F})$. The image is self-centralizing in $\widehat G$. The nonzero weights of algebraic additive root subgroups for this torus must be exactly the coroots of the geometric root datum of $G$ at $T$, expressed by `GroupScheme.IsRootDatumOf`. In matrix coordinates `IsDualRoot` uses an injective additive one-parameter group with polynomial entries. For each $\sigma\in\Gamma_F$ some lift in the L-group must induce on $j_T$ the dual torus action $z\mapsto z\circ\sigma^{-1}$.

For an isomorphism $e:T_{\bar F}\to T'_{\bar F}$ the comparison condition is

$$e\text{ is induced by geometric conjugation in }G
\quad\Longleftrightarrow\quad j_T\circ\widehat e\text{ is }\widehat G\text{-conjugate to }j_{T'}.$$

Here `dualPullback` is precomposition with $e_*$ on cocharacters. For $T=T'$ this identifies the Weyl group actions, so the reflection attached to each coroot on the original side is also specified on the dual side. For different tori the condition transports a single choice of duality over all the tori. The existence assertion includes these comparisons and does not assert uniqueness of the matrix realization.
