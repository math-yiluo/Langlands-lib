# Detecting the neutral subgroup after scalar extension

This characteristic-zero lemma passes from a comparison of geometric tangent spaces to neutral subgroups. It is used in the approach to the centralizer problem in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.1, pp. 385–387, via the finite prime-to-residue-characteristic part of a point.

Let $K/k$ be any field extension with $k$ of characteristic zero. Let $Z,W$ be represented closed subgroup functors of an affine group $G$ locally of finite type over $k$. Assume $\operatorname{Lie}(Z_K)=\operatorname{Lie}(W_K)$ as subspaces of $\operatorname{Lie}(G_K)$.

`NeutralTangentStatement` asserts that the Lie subspaces agree over $k$ and that for every smooth closed subgroup inclusion $i:D\to G$, the map $i$ presents the neutral subgroup of $Z$ exactly when it presents that of $W$. Here `IsNeutralRepresentative` means that $D$ is connected and maps by an open immersion to a representing group, compatibly with the inclusion in $G$. Disconnected components may differ. The characteristic-zero assumption allows Cartier smoothness for the intersection with $D$.
