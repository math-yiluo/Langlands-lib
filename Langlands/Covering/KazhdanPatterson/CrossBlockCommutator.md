# The commutator of distinct blocks in the ambient cover

Let \(g\) and \(h\) be in distinct standard Levi blocks. Suppose a
central cocycle on the ambient general linear group has the
Kazhdan–Patterson diagonal formula with symbol \(H\) and parameter
\(c\). The commutator of any lifts of these block elements is
the central coefficient
\[
H(\det g,\det h)^{2c+1}.
\]
`ambientCrossBlockCommute_iff` expresses commutation by the triviality
of this coefficient. In particular it is trivial when either determinant
is an \(e\)-th power and \(A\) is killed by \(e\).

For diagonal matrices in the two blocks, the concatenated diagonal
tuples have disjoint supports. The coordinatewise factor in the torus
commutator is therefore trivial. The determinants of the concatenated
tuples give exactly the determinants of the two original blocks.

Fixing a base point gives a commutator character on its centralizer.
The other block lies in this centralizer. Comparing this character
with the stated determinant character reduces their equality to
the diagonal torus of that block. The coefficient group is killed
by an exponent nonzero in the field, so the ratio character kills
transvections. Diagonal–transvection induction extends the equality
to that block, and skew symmetry allows the same argument in the
first block.

`ambientCrossBlockCommutator` gives the mixed-block consequence of
Banks, Levy, and Sepanski, *Block-compatible metaplectic cocycles*,
§3, Theorem 11, printed pp. 156–158 (PDF pp. 26–28), with the full
determinant twist.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
