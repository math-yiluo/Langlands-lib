# Standard nilradical weights in split types B and C and in unitary groups

For a p-adic field $F$, consider either a split odd special orthogonal or symplectic group over $F$, or a quasi-split unitary group for a quadratic extension $E/F$. Take any standard parabolic $P$ described by cuts and its Levi datum $L$ in the corresponding Tits frame.

`StandardNilradicalWeightsStatement` identifies two finite sets of weights on the split centre. The first, `nilradicalWeights`, consists of the restrictions of absolute coroots $r$ for which there exists a split central cocharacter $y$ of $L$ satisfying both of the following conditions.

* Every nonzero matrix entry $(i,j)$ of every element of $P$ has $y$-exponent at $i$ at least that at $j$.
* The coordinate pairing $r\cdot y$ is strictly positive.

The second, `positiveWeights`, consists of the nonzero restrictions of the positive absolute coroots. The equality is an equality of sets, so several absolute coroots may contribute a single weight.

This is a matrix formulation of the identification needed to compare the parabolic and Weyl normalizations in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.7 and Appendix A.6, proof of Proposition 1.7.2. The archimedean application is separate.
