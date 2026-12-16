# Jacquet modules of a single segment quotient

The ordinary general linear calculation underlying the twisted derivatives of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3, involves the segment representations associated with individual Jordan blocks. Here the normalized Jacquet module of a single segment quotient is shown to have length at most one. The calculation allows arbitrary segments, without a unitarity or self-duality condition.

For a $p$-adic field $E$ with its topological data and a smooth complex representation $A$ of $\mathrm{GL}_n(E)$, `SymmetricBlocks.SegmentModel` consists of a segment $\Delta$ of degree $n$ and evidence that $A$, after transport along the degree equality, is an irreducible quotient of its increasing segment induction. Thus `simple` and `finite` give irreducibility and finite length directly.

`ordered` applies `Classification.segmentQuotientJacquetFactors` to any ordered shape $B$. If the Jacquet module is nonzero, its block sizes are multiples of the cuspidal rank of $\Delta$, and the normalized Jacquet representation is equivalent to the external tensor of quotients for subsegments. Each such quotient is irreducible, hence of finite length and admissible by finite-length admissibility for general linear groups. Schur's lemma supplies scalar endomorphisms, so `FiniteTensor.isIrreducible_external` gives irreducibility of the tensor, and the equivalence carries it back to the Jacquet representation.

`symmetric` applies this to the blocks $(d,m,d)$ for $d>0$, where $m=0$ means two blocks of rank $d$. Pullback along the coordinate equivalence preserves irreducibility. In the nonzero case the cuspidal rank divides both $d$ and $m$, with the second assertion automatic at $m=0$.
