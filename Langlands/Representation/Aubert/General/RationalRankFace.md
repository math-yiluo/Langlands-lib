# The signed comparison at fixed cuspidal rank

Fix a standard parabolic $P_K$, its opposite $Q$ for a standard cocharacter and a lift of the longest representative for $K$. Use the rational points of the Levi scheme for the target of both Jacquet functors. Let $r$ be the number of ambient simple roots and $s=|K|$ the number of simple roots in the Levi. For $t\le s$, `rationalRankFaceMap` gives a natural transformation
$$
T_M(s-t)\,r_Q \longrightarrow r_{P_K}\,T_G(r-t)
$$
on smooth representations. The notation $T$ denotes the terminal cokernel of the complex in the indicated degree. This specializes the signed comparison to the degrees for the rank categories of AGIKMS, Appendix B.1–B.2, toward Theorem B.2.3(5).

The image of the embedding of inner labels is the associated set of $K$ and therefore has size $s$. Thus $r-s+(s-t)=r-t$. `Comparison.cellMapDegree` transports the target of the signed cell map across such a degree equality. The lemma `cellMapDegree_surjective` reduces a surjectivity test after inner Jacquet restriction to the original test by substituting equal degrees.

Suppose that $A$ belongs to the ambient support category for $I$ of size $t$. The comparison on $A$ is surjective after inner Jacquet restriction at **every** retained set $J$ of size $t$ (`rationalRankFaceMap_inner`). Let $H$ be the ambient retained set corresponding to $J$ in $K$. There are two cases.

* If $A$ lies in the support category for $H$, use `rationalFaceMap_surjective` and the degree comparison.
* Otherwise $r_H T_G(r-t)A$ vanishes. Indeed, the terminal quotient retains the support at $I$. Any associated set of $I$ contained in $H$ would have the same cardinality as $H$ and so equal it. Association invariance would then put $A$ in the support category for $H$. This proves the exclusion needed by the support category Jacquet vanishing theorem. The product formula for radicals now makes the iterated Jacquet module zero. Every vector is represented by a double class, and equality modulo the radical at $H$ implies equality of double classes.

If the target $r_{P_K}T_G(r-t)A$ has rank $t$ in the Levi, `rationalRankFaceMap_surjective` applies `rationalAubertRank_surjective` to these tests. The comparison itself is then surjective on $A$.
