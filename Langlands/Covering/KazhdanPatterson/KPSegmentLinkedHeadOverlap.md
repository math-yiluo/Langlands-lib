# The cosocle formula for overlapping segments

In an `OverlapPresentation` of two segments in precedence order, the union
starts before the second segment. The `leftPrefix` is the part of the union
strictly before the second segment. Splitting the first segment at that point
gives the prefix and the intersection. The intersection is contained in the
second segment. The prefix has weak support disjoint from both the
intersection and the second segment.

`KPOverlappingSegmentHeadFor` states that the ordered product of the two
cosocles has irreducible head the product of the intersection and union
cosocles at the same outer central character. The statement includes the
equality of total degrees. It is the nonempty-intersection cosocle
formula of Proposition 7.4 in the parameter-\(c\) Hilbert-symbol
Kazhdan–Patterson family. [Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)

`kpOverlappingSegmentHeadFor` uses a common interval presentation and
transports the four factors along weak equivalences at their respective
degrees. In this presentation the first segment and the union both split
after the prefix. The nested commutation hypothesis makes the product of
the intersection cosocle with the second cosocle irreducible in both
orders. The support of this product is the sum of those two supports,
so it is disjoint from the support of the prefix cosocle. Nested
commutation also identifies both orders of the intersection and union
product. Reassociation and the disjoint-support head property then give
the head at the original outer character.
