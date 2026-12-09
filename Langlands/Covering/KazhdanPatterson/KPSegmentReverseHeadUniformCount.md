# The uniform Jacquet count of the head of a reverse segment product

For a preceding pair of segments of lengths \(a,b\) and actual overlap length
\(j\), the irreducible head of the reverse product of segment socles has
uniform Jacquet length \(\binom{a+b}{j}\).
`KPReverseSegmentHeadUniformCountFor` gives existence of such a head and
computes its length.

When there is an overlap, choose socles for the union and intersection.
Their scalar power products multiply to the power product of the original
pair, so the new product exists at the original compatible central
character. The reverse-order formula identifies it as the irreducible
head. The two-block Jacquet count applies with segment lengths \(j\) and
\(a+b-j\).

For disjoint segments, the original character is compatible with the
union word. Its socle exists at that character, and the disjoint
reverse-order formula identifies it as the head. Its uniform Jacquet
module has length one.

The segment and central character conventions are those of
Kaplan–Lapid–Zou, §4 and §7.1. The comparison with the reverse product
implements the head term of the identity in Lapid–Mínguez, Appendix A,
Lemma A.9.
