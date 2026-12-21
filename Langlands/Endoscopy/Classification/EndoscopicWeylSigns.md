# Ordered split block rows

`Langlands.Endoscopy.Classification.EndoscopicWeyl.SignStatement` states a
finite coefficient identity for `LeviSubdivision.Rows`. For natural numbers
\(r,r_+,r_-\) with \(r_++r_-\leq r\), the rows are as follows.

* `levis r` consists of ordered lists \(a\) of positive block sizes whose sum
  is at most \(r\). Its subtype `Parabolic r` includes the empty list. The
  ambient dimension is the length \(\ell(a)\).
* `weyl rp rn a` enumerates decompositions \(a_i=x_i+y_i\) with both parts
  nonnegative and with sums bounded by \(r_+\) and \(r_-\), respectively.
* `target` deletes zeros from the two lists independently, preserving order.
  `target_mem` verifies that the result belongs to the product of the two
  smaller sets of lists. Its dimension is the sum of the two lengths.

Write \(N_a(b,c)\) for the number of decompositions with target \((b,c)\).
The assertion `(rows r rp rn).Signs` says that for every such pair
\[
  \sum_a (-1)^{\ell(a)} N_a(b,c)=(-1)^{\ell(b)+\ell(c)}.
\]
For example, for \(r=2\), \(r_+=r_-=1\) and \(b=c=[1]\), the two orders
of the separate blocks contribute \(+2\) and the joint block contributes
\(-1\).

## Origin and scope

The model comes from Hiraga, *On functoriality of Zelevinski involutions*
(2004), (1.1), Proposition 2.2 and Lemma 2.3, and Xu, *On Mœglin's
parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*
(2017), Appendix A, Proposition A.1. Replacing the semisimple rank of
each Levi by the ambient split rank minus its split central dimension
cancels the ambient rank signs in (1.1). In the block coordinates for
relative types \(B,C,BC\), one split parameter per general linear block
gives the length sign. The row labels model the intersections of each
ambient block with the two ordered sets of factor coordinates. The rank
inequality allows unused ambient coordinates. A joint block represents
equal parameters on the two sides and is essential for the coefficient.

The Lean statement concerns these explicit lists and their multiplicities.
Using them for a transfer formula requires identifying its parabolics,
admissible Weyl classes, dimensions and target map with these data. This
module does not establish that identification or a character identity.
There are no orientation labels for split type \(D\) in these rows.
