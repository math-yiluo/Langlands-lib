# Reversed columns and the pinned action on parabolic orbits

`ColumnOrbits.OutsideIn` expresses the order of the paired columns in the
proof of AGIKMS, arXiv:2410.13504v3, Lemma 4.1.4, §4.3, p. 84. It places
the two members of each pair at equal distances from opposite ends. With at
most one singleton, the permutation of columns is reversal. Indeed, a fixed
index is at distance at least $r$ from each end, and the list has length
$2r+t$ with $t\leq 1$. Equal sizes in each pair imply that the block shape
is symmetric. The permutation preserving positions within each matched
block differs from full coordinate reversal by a block Weyl element.
`ColumnOrbits.partner_reversal` therefore computes the partner double
coset using full reversal on both sides.

`twist_orbit` identifies the actual parabolic orbits of the pinned twist.
For a permutation $w$ write $p(w)$ for its matrix and $d$ for reversal.
The entry formula for the twist shows that
$\theta(p(w)^{-1})p(dwd)$ is diagonal, hence belongs to the source
parabolic. The twist preserves both parabolics when the shapes are
symmetric. These facts send the double coset represented by $p(w)^{-1}$
to the one represented by $p(dwd)^{-1}$.

In `GLComplex.Columns.exchange_of_reversal` the target shape comes from
a stable cut. The hypotheses include an involutive twisting operator and
preservation in both directions of the kernel of evaluation at the identity
in the column realization. Right translation and twisted equivariance
transport the kernel comparison to every point. The orbit calculation
and `exchange_of_orbits` then give the two support conditions on the
normalized Jacquet module. This argument treats at most one fixed column.
It does not compare the actions on fixed graded pieces.
