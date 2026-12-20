# Compact representatives for a regular split orbit

Let $N$ be the determinant-norm-one subgroup of $\mathrm{GL}_2(\mathbb A_F)$, $Z$ its diagonal subgroup and $a=\operatorname{diag}(s_0,s_1)$ for two distinct elements of $F^\times$. Given a compact set $C\subset N$, `exists_compact_split_conjugators` constructs a compact set $S\subset N$ such that

$$
 g^{-1}ag\in C\quad\Longrightarrow\quad Zg\in\{Zh:h\in S\}.
$$

This is a rank-two consequence of adelic Iwasawa decomposition. The continuous map `splitShear` sends $t$ to the upper unipotent matrix $u(t)$ with upper right entry $t$. Factoring the upper triangular matrix in Iwasawa decomposition gives $g=z u(t)k$ with $k$ in the standard compact subgroup $K$. The determinant norm is trivial on $K$ and on $u(t)$, so $z\in Z$.

Now $u(t)^{-1}au(t)=k(g^{-1}ag)k^{-1}$ has upper right entry $(s_0-s_1)t$. Multiplying that entry by the diagonal adèle of $(s_0-s_1)^{-1}$ recovers $t$ continuously. The resulting image $B$ of $K C K^{-1}$ is compact. Intersecting $u(B)K$ with the closed subgroup $N$ gives the required $S$, which contains $z^{-1}g$ for every such decomposition.
