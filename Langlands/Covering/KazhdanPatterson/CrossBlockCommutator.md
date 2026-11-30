# The commutator of distinct blocks in the ambient cover

Let \(g\) and \(h\) be in distinct standard Levi blocks, and let
\(\sigma\) be a central cocycle on the ambient general linear group
with values in an abelian group \(A\). The formula below has three
hypotheses, all of which are used:

- on pairs of diagonal matrices \(\sigma\) is the Kazhdan–Patterson
  torus pairing with bimultiplicative symbol \(H\) and parameter \(c\);
- \(H\) is skew-symmetric, \(H(b,a)=H(a,b)^{-1}\);
- there is a natural number \(e\) with \(a^e=1\) for every \(a\in A\)
  whose image in the field \(F\) is nonzero.

Under these hypotheses the commutator of any lifts of the two block
elements is the central coefficient
\[
H(\det g,\det h)^{2c+1}
\]
(`ambientCrossBlockCommutator`), and `ambientCrossBlockCommute_iff`
expresses commutation of the lifts by the triviality of this
coefficient. In particular, under the same hypotheses, the lifts commute
when either determinant is an \(e\)-th power. The diagonal law alone
does not suffice: the exponent condition is what makes the ratio
character trivial on transvections, and it fails for instance over a
field of characteristic \(2\) with \(A=\{\pm1\}\).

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
