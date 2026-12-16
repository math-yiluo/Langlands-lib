# Counting lines and planes in an orthogonal real Weil parameter

`Langlands.Endoscopy.Real.realOddBlocks` proves both equivalences of
[`RealOddBlocksStatement`](RealOddBlocksStatement.md). For a given
multiplicity-free decomposition `D` into orthogonal irreducibles of the real
Weil group, an odd block occurs exactly when the decomposition contains the
trivial line, the sign line and $m$ planes. In the absence of odd blocks
there are $m+1$ planes.

This count is a deduction for the stability question in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix E.1,
pp. 195–196 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof takes the block decomposition as input. The connection with
stability through the centralizer criterion is the separate implication
`RealOddBlocksStatement.stable`.

## Proof

Write $I$ for the index set and $d_i$ for the dimension of block $i$.
By `RealWeil.irreducible_finrank_le_two` and `D.pos`, each $d_i$ lies
between one and two. An even block is therefore a plane. On any set $S$
of planes the sum of the dimensions is $2|S|$. For an odd block,
`isRealLine_of_odd` uses orthogonal parity to give one of the two lines.
Both are trivial on the complex subgroup, and the lift $j$ acts by $+1$
or $-1$. Two lines with the same sign are equivalent by `IsRealLine.equiv`,
which `D.distinct` excludes at distinct indices.

Suppose $d_i$ is odd. If every other block were a plane, separating $i$
with `Finset.add_sum_erase` in `OrthogonalBlocks.real_dimension` would give
$$
2(m+1)=d_i+2|I\setminus\{i\}|,
$$
contradicting parity. A second odd block thus exists. The two signs must
differ, so we can order the indices as $p$ for the trivial line and $q$ for
the sign line. A third odd block would repeat a sign, so every block in
$S=I\setminus\{p,q\}$ is a plane. Separating both lines gives
$$
2(m+1)=1+1+2|S|,\qquad |I|=|S|+2=m+2.
$$
Lean uses `Finset.card_erase_add_one` twice and `omega` for the arithmetic.
Conversely, the trivial line in `D.HasRealLines` witnesses an odd dimension.

If no dimension is odd, applying the plane sum to all of $I$ gives
$2(m+1)=2|I|$ and hence $|I|=m+1$. Conversely, dimension two at every
index rules out any odd dimension.
