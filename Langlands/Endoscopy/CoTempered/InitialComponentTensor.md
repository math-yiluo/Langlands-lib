# Tensor comparison of assigned extensions

`InitialComponentTensorStatement` is a derived reduction for the full Levi label in the Aubert comparison used in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129.

Let $L,H$ be local groups with locally compact nonarchimedean identity subgroups, index-two data $D,E$, terminal data $C,R$ on finite ordered sets, and Aubert models $M,N$. Fix labels $\pi,\tau$ respectively and center ranks $Z,W$. For each label assume `InitialComponentTensor.Input`. This requires `LabelTerms` for some terminal degree with the Haar measure restricted to the identity subgroup, and finite length of the individual induction–Jacquet terms of the restriction.

Let $G$ be a locally compact, Hausdorff, totally disconnected, $\sigma$-compact nonarchimedean group. Fix a continuous group isomorphism $e\colon L\to G\times H$ and an irreducible smooth complex representation $A$ of $G$. Assume the correction $Z.\mathrm{correction}(D)$ equals the pullback of $W.\mathrm{correction}(E)$ by the second coordinate of $e$. Let $X_k$ and $Y_k$ denote the full homogeneous degrees with the signed actions on the two sides. Assume for every $k$ that

$$X_k\simeq e^*(A\boxtimes Y_k).$$

Then the representative of $M.\mathrm{dual}(\pi)$ is isomorphic to the pullback under $e$ of $A$ tensored externally with the representative of $N.\mathrm{dual}(\tau)$. The degree isomorphisms need no compatibility with the differentials.
