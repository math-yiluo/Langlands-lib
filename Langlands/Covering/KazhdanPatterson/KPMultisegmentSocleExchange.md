# Subrepresentations of an ordered pair of segment socles

`KPMultisegmentOrdering.IsSubquotientOfSocleProduct` expresses that a
representation is a subquotient of a product of the segment socles in the
specified order, at the given central character.
In the Hilbert-pairing Kazhdan–Patterson family of
`KPMultisegmentClassificationStatement`,
`KPMultisegmentOrdering.repLength_eq_two_of_isSocleProduct_pair` assumes
`KPTwoSegmentProductStatement` and weak linkage of the two segments. It
identifies their product with induction from the ordered two-block Levi
and applies Proposition 7.4 to obtain length two. This length bound gives
the hypothesis of `SmoothRep.isSubrepresentation_or_isQuotient_of_isSubquotient`.

`KPMultisegmentOrdering.exists_largerWeight_of_isSubrepresentation_of_pair`
assumes `KPSegmentSocleHeadStatement`, `KPOneBlockProductStatement`, and
`KPTwoSegmentProductStatement` for the same family. For a weakly preceding
pair, choose a weakly equivalent representative of the first segment that
precedes the second. Replace the pair by the intersection followed by the union,
using just the union if the intersection is empty. The scalar-product identities for the two cases
give compatibility for the same central character. The socle identification
of Proposition 7.4 then places the given irreducible subrepresentation in
the new product. The union has degree strictly larger than each original
degree, and the total degree is preserved. These inequalities give the
strict increase in the sum of squared degrees.

These are consequences of the two-segment product and one-block product
properties used in the classification. [Kaplan–Lapid–Zou,
Proposition 7.4 and Theorem 7.5](https://doi.org/10.1090/ert/659)
