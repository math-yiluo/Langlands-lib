# Integral spanning by segment socle monomials

`localFieldSegmentMonomialSpanning` proves the published
`LocalFieldSegmentMonomialSpanningStatement` exactly. It applies
`localFieldSegmentMonomialSpanning_of_triangularity`, which derives spanning
from any proof of `LocalFieldSegmentMonomialTriangularityStatement`, to the
Library theorem `localFieldSegmentMonomialTriangularity` from
`Langlands.Representation.Aubert.LocalFieldSegmentMonomialTriangularityProof`.

The span consists of integral linear combinations of the finite products of
actual segment socle classes in the graded exact Grothendieck group.
`orderedProduct_class` identifies the homogeneous class of a normalized
ordered product of segment socles with the product of the homogeneous
classes of its factors in `inductionRing`. The proof matches this ring
product with the list fold in `segmentSocleMonomial`. Proof irrelevance
identifies the witness used by `inductionRing` with each binary induction
exactness and finite-length witness quantified in the statement.

In each positive rank the triangularity proposition supplies a well-founded
relation on the irreducible classes and a normalized ordered product for each
class. The maps `factorMap` and `GeneralLinear.realizeIrreducibles` identify
the exact group in that rank with the finitely supported integer sums of
irreducible classes. Subtract the selected irreducible class from its
ordered product. Its coordinate in the difference vanishes because its
multiplicity in the product is one. Every class with nonzero coordinate in
the difference is strictly lower, so well-founded induction puts the
difference in the monomial span. The ordered product already belongs to that
span, which therefore contains the selected irreducible class and all
integral combinations of such classes.

The empty monomial gives the class of the trivial rank-zero line.
`inclusion_zero_eq_smul` makes every rank-zero class an integer multiple
of this line, and `DirectSum.sum_support_of` expresses each graded class as
a finite sum of homogeneous classes.

This proves the spanning clause of Zelevinsky's Corollary 7.5 using the
multiplication of §1.7. The source proves a basis statement by inverting
finite triangular matrices with diagonal one. Here well-founded induction
on the triangular relation gives the required integral spanning directly.

The retained source is `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`,
§1.7, printed pp. 172–173, Theorem 7.1, p. 192, and Corollary 7.5, p. 193.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
