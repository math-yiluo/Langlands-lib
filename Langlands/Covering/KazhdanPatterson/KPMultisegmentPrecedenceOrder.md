# Ordering a genuine multisegment

`segmentFirstMemberNorm` evaluates the norm of the scalar of a fixed lift on the first
member of a segment. At a uniformizer, the determinant of the lifted scalar has absolute
value strictly between zero and one in positive rank. The norm is strictly decreasing
along the segment because its real reducibility step is positive. Consequently the first
norm is the largest one on the support, and distinct positions give distinct classes.
For segments in precedence order, the two first positions lie on a common cuspidal line
and their strict inequality gives the reverse strict inequality of norms.

`KPMultisegment.exists_precedenceOrdered_of_exponent_invariant` assumes invariance of
the reducibility exponent under weak equivalence of the bases. Weakly equivalent
segments admit presentations with the same starting index. Their bases agree on the
small centre and their exponents agree by the premise, so the first norms agree.
Thus weak precedence also strictly decreases the first norm. Sorting the enumerated
multiset by increasing first norm supplies the required order, and permutation
invariance of the sum of degrees gives the index of the resulting enumeration.
This derives the enumeration assertion in Kaplan, Lapid, and Zou, Theorem 7.5
from exponent invariance and the small-centre scalar calculation. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

The scalar product on a segment uses all of its member positions. Injectivity of the
member classes identifies that multiset of classes with the segment support counted once
per class. The product therefore agrees under any change of presentation. For weakly
equivalent segments with the same starting index in their chosen presentations, equality
of the base scalar and of the real exponent implies equality position by position.
`KPMultisegment.scalarProduct_eq_of_weakEquivalence` multiplies these equalities over the
matched segments.
