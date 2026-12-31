# Cuspidal pairs and the sign of a mixed rectangle

`shape_rectangles` retains the dimensions and common unitary cuspidal class in
the calculation of `rowLabel_shape` in `MixedTadicLabels`. The base parameter
is represented by an Artin block with special factor of dimension \(a\).
Temperedness puts its segment at center zero. Writing that segment on a
unitary cuspidal line \(\rho\), the source has label \(a(2,a)^\rho\).
For the swap, the trace of the diagonal action on the special factor splits
into \(a\) powers of the norm. The trace of the other factor is that of
the two-dimensional special representation. Additivity of the Artin label
and compatibility with twists give \(a\) segments of length two, hence
\(a(a,2)^\rho\).

`RowContext.word_pairs` considers a list of length \(2a\) that enumerates the
cuspidal content of the row label. Assume every entry and the entry opposite
it are \(\rho|\det|^s\) and \(\rho|\det|^{-s}\), respectively, for some real
\(s\) depending on the position. The ranks are then equal. Use `weilColumns`
to lift the list to Weil classes. Injectivity of the cuspidal realization
ensures that this lifted list enumerates the original multiset with all
multiplicities. Parity makes this multiset stable under duality.

The norm of the scalar character at a uniformizer on the real twist line is
\(q^{-\operatorname{rank}(\rho)s}\), since \(\rho\) is unitary. It is
strictly decreasing in \(s\). The pinned twist inverts this norm by
`Matched.norm`. Thus the dual of each lifted class has the cuspidal label
at the opposite position. Injectivity identifies the Weil classes themselves.
This also gives the required equivalences for `CuspidalWord.Paired`.

Split the lifted list into two halves. Reindexing the second half by
reversal gives the dual of the first, so the multiset is \(P+D(P)\) with
\(|P|=a\). Applying `DualPairs.pairCount_add` to the empty remainder gives
exactly \(a\) pairs and `MixedCross.sign` is \((-1)^a\). In particular,
repeated self-dual classes in these halves are counted in pairs.
