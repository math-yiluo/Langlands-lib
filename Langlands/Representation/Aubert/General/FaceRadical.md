# Successive coinvariants along a conjugated face

Let $Q=M\ltimes N$ with closed $N$, let $b\colon B\simeq M$ be a topological group isomorphism, and choose $n\in G$. `FaceStage.IsProduct N b n V W` means that $n W n^{-1}=b(V)N$ as sets. Assume that every compact subset of $V$ lies in a compact subgroup of $V$.

For a smooth $G$-representation $A$, `coarseJacquet` takes the normalized $N$-Jacquet module in $B$-coordinates. Write $X$ for this module. `collapseEquiv` is the linear equivalence

$$
 X_V\longrightarrow A_W,\qquad [[a]_N]_V\longmapsto [n^{-1}a]_W.
$$

The inverse sends $[a]_W$ to $[[na]_N]_V$. The open-kernel positive modulus on $B$ is trivial on $V$ by the compact subgroup hypothesis. Thus the first normalization contributes no twist to the relations for the second quotient. Both lifts are well defined by the product identity, and the two composites are identities on the generating classes.

This calculation isolates the vector-space identification used to compare terms of the signed complexes of AGIKMS Appendix B.1–B.2. No action of a fine Levi is asserted for this equivalence.
