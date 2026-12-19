# Pinned pullback of the quotient in stages

`PinnedRowsStatement` identifies the second column in the proof of
AGIKMS, Theorem 3.4.2, pp. 71–74, in the row model of §3.3. It is the
compatibility needed to use the middle rectangle on the twisted data.
It applies to any family of row intertwiners.

Write \(Y_i\) for the product of the blocks \(\delta_{ia}\) twisted by
real exponents \(v_{ia}\), and let \(q_i:Y_i\to J_i\) be intertwining
maps. `thetaRefinement` reverses the outer list and each inner list.
`thetaRowBlocks` applies the pinned twist to each entry in this reversed
order, and `thetaOffsets` negates the corresponding exponents. Flattening
these lists yields the reversed shape and the pinned inducing data of
the original flattened family. The statement also gives transport of
temperedness of the entries, strict decrease of the offsets and the
unitarizable irreducible quotient property, each under its own hypothesis.

For the row originally numbered \(k\) and now numbered \(i\), use
`yEquiv` to view real twisted induction as complex-parameter induction.
`IsPinnedRows` requires, for each \(x\in Y_k\), a vector \(y\) in the new
row satisfying
\[
 y(g)=\operatorname{rev}_{\otimes}\bigl(x(\theta(g))\bigr),
 \qquad q^\theta_i(y)=q_k(x).
\]
The tensor reindexing is `thetaTensor`. The pulled-back representation
of the quotient has the original vector space. The family \(q^\theta\)
exists uniquely, and preserves surjectivity when all row maps are onto.

With zero outer shift, let \(d\) and \(d^\theta\) be `fromRows` for these
two families, and \(P,Q\) the pinned pullbacks on the flattened and
coarse inductions respectively. `PinnedRowProjection` asserts
\(d^\theta=Q d P^{-1}\). The heterogeneous equality accounts for the two
descriptions of the flattened data and for the negative of the zero
outer parameter. This is an identity on the whole induced spaces.
