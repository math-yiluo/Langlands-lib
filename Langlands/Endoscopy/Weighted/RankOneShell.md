# Rank-one weights from the opposite chamber

In the transverse calculation for the weighted Lie fundamental lemma one needs the full projected height of an element of a chamber radical. This module reduces that calculation in relative rank one to a condition on the opposite Iwasawa factorization.

For an absolute root $i$, write $v_i$ for the vector representing its coroot in the invariant Euclidean frame, and $p_i$ for its orthogonal projection to the fixed Levi flat. `LocalLevi.CorootPole` requires the integer order of each rational Levi character $\chi$ on $m$ to be $-\langle\chi|_T,i^\vee\rangle$. This is the valuation of the coroot at a simple pole. `LocalLevi.OppositePole` at the second chart requires a factorization $g=n' m k$, with $n'$ in that chart's radical, $m$ satisfying this character condition, and $k$ integral. The hypotheses use an oriented root.

The argument has three parts.

1. In a relative line every restricted root is a multiple of a single nonzero vector $v$. A regular point pairs nontrivially with $v$. Indeed, if the pairing were zero, regularity would imply that every restricted root vanished. Then $v$ would be central and orthogonal to the center, contradicting its choice. Thus the sign of the pairing determines the chamber. Two distinct chambers exhaust all possibilities. The chamber equivalence carries this conclusion to rational charts.
2. The first height is zero for $g$ in the first radical. The second height is the valuation height of $m$. The height convention negates the integer order. Orthogonal projection preserves rational character evaluations, hence the lift of this height is $p_i$ by injectivity of character evaluation. The negative height vertices are exactly $0$ and $-p_i$. The projected coroot belongs to the relative space, so the segment volume is $\lVert p_i\rVert$.
3. If the opposite factorization holds for all nonintegral radical points on the lattice support and the common Levi to ambient discriminant ratio is $r\ge 1$, `LocalLieFamily.value_of_oppositePole` gives $\lVert p_i\rVert(1-r^{-1})$ times the mass with the same class coefficients. This last step uses `LocalLieFamily.value_of_radicalShell`.

The factorization and the discriminant ratio are inputs to this result.
