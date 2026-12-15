# Jacquet contraction at diagonal reduction level

`kpCellDiagonal` and `kpCoveredCellDiagonal` package a diagonal and its
$n$th power lift as central elements of the respective diagonal Levi
subgroups. The first Levi is abelian. For the second, the commutator of
two lifts of diagonal matrices belongs to the central kernel, which is
killed by $n$.

For strictly increasing multiplicative valuations, `kpRegularCell_contraction`
proves Iwahori contraction for the subgroup reducing to the diagonal.
It uses `principalLevelBorelContraction` at level one. Enlarging that
level by integral diagonals preserves both radical intersections and
retains the factorization by the two radicals and the Levi. The diagonal
representative commutes with the enlarged Levi part.

`kpCoveredRegularCell_contraction` proves contraction of the corresponding
split subgroup by the power lift when $n$ is nonzero in the local field
and prime to its residue characteristic $p$. The splitting must be defined
on the subgroup of diagonal reduction. On either radical intersection the
canonical section and the given splitting agree. Indeed, the $p^j$-powers
of the base point tend to one by the first congruence condition, and
continuity gives the same limit for the canonical lift. Its $n$th power
lies in the split subgroup by independence of powers from the choice of
lift. Coprimality then gives membership of the lift itself. This allows
`LocalSplitData.lift_isIwahoriContraction` to transport the contraction
for the powered tuple.
