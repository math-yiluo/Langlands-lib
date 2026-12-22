# Face comparison from restricted subgroups

For a subset $L$ of the ambient simple roots and an equivalence $a$ from the inner roots onto $L$, `rootEmbedding` forgets the subtype after applying $a$. The complement of the face of a removed subset $s$ is the image of the retained roots under this embedding. In particular the retained subset for $s=\varnothing$ is $L$.

`comparisonOfRestriction` builds the data for comparing normalized Aubert terms from subgroup membership equivalences. Suppose conjugation by $n$ takes the parabolic and radical at the empty inner index to $Q=M\ltimes N$ and $N$. Every finer parabolic and radical on the face lies between the original radical and parabolic by monotonicity and the semidirect decompositions. To identify any such subgroup $T$ after conjugation it suffices to know which elements of $M$ it contains. Indeed, write $x\in nTn^{-1}$ as $mu$ using the coarse projection. Since $u\in N\subseteq nTn^{-1}$, one also has $m\in nTn^{-1}$. Conversely the subgroup contains all products of these Levi elements with $N$.

The resulting product identities give `FaceStage.Comparison` for the families in removed-root coordinates. This reduction permits restricted parabolic and radical transport to be used in the normalized complexes of AGIKMS, Appendix B.1–B.2.
