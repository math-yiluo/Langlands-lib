# Exchange of the full segment and the extracted block

Let the inducing parabolic $L$ have GL rank $n$ and the Jacquet parabolic $P$ have rank $m=\operatorname{rank}(\rho)$. Choose a rank $m$ parabolic $Q$ in the residual group of $L$ and a rank $n$ parabolic $N$ in that of $P$, with the same remaining group. `TableLevi.Exchange` describes a surviving orbit whose source radical is the radical of $Q$ in the residual coordinate. On the Levi of the intersection, conjugation exchanges the two linear blocks as specified by `segmentProjection`.

`StarSegmentExchangeStatement` deduces `SegmentImage` for the actual support grade. It requires sigma compactness, induction topology for $L,P,N$, compact subgroup limits for the radicals of $L,P,Q$, the two table entries for $Q,N$, admissibility of the lower Jacquet module, and an actual table Jacquet action. The proof does not require equality of $m$ and $n$.

This identifies the middle contribution to the derived segment expansion used for AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. Existence of the indicated orbit is a separate geometric question.
