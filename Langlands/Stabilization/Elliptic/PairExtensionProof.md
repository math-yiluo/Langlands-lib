# Constructing the elliptic Galois extension

`pairExtension` proves `PairExtensionStatement`. The construction follows the existence argument in R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. The proof includes the topology needed for the matrix formulation.

Write $j$ for the dual torus embedding, $s=j(u)$ and $H=Z_{\widehat G}(s)^\circ$. The subgroup `lifts` consists of pairs $(g,\sigma)$ in the L-group with $g j(v) g^{-1}=j(\sigma v)$ for every $v$. It maps onto the absolute Galois group by the lifting property of the dual model. The action law gives closure under products and inverses. For such a lift,
$$
 s g s^{-1}=c(\sigma)g,\qquad c(\sigma)=j(u(\sigma u)^{-1}).
$$
Conjugation by $g$ thus preserves the centralizer of $s$, since $c(\sigma)$ is central in $\widehat G$. It preserves the identity component by continuity. Hence the products $(hg,\sigma)$ for $h\in H$ and $(g,\sigma)$ in `lifts` form a subgroup $E$. The same conjugation identity holds for these products.

The weight description in `IsDualEmbedding` makes $s$ conjugate to a diagonal matrix, proving semisimplicity. To put $j(\widehat T)$ in $H$, choose a lattice basis and logarithms of the values of a point $v$ on it. Extend these logarithms linearly to $f$ on the lattice. Exponentiating $t f$ for $t\in\mathbb C$ joins the identity to $v$. Both the matrices and their inverses vary continuously by the weight description, and they centralize $s$. A lift over the identity centralizes $j(\widehat T)$ and hence belongs to this same torus by self-centrality. This proves that the kernel of $E$ is exactly $H$.

For closedness, first consider the continuous section of the **ambient** L-group. On some open subgroup its matrices have distance less than one from the identity in the operator norm. By compactness this distance attains a maximum $d$ at some matrix $A$. As $A^2$ lies in the same image,
$$
 2d\leq \lVert A^2-I\rVert+\lVert(A-I)^2\rVert\leq d+d^2.
$$
Thus $d=0$. Intersecting this open subgroup with the open kernel of the action on the cocharacter lattice gives $U$ with $(1,\sigma)\in E$ for $\sigma\in U$. Over $U$ the subgroup is $H\times U$. The kernel $H$ is closed as a connected component of a closed matrix centralizer. Therefore $E$ is locally closed at the identity and is closed. This argument supplies no section of $E$ over the full Galois group.

Finally, an element of $H$ centralizing $E$ centralizes the dual torus and so equals $j(w)$. Commutation with the individual lifts forces $w$ to be Galois fixed. Its restriction to the simply connected preimage torus belongs to a finite group by `kottwitzGroup_exact` and ellipticity of $T$. Choose a lift for each of these finitely many values. Two points with equal restriction have central ratio by the centre hypothesis. The fixed centre of $H$ is therefore covered by finitely many cosets of the closed subgroup $Z(\widehat G)$. The union of the cosets disjoint from the centre is closed. Preconnectedness forces the identity component to lie in the centre, proving ellipticity.
