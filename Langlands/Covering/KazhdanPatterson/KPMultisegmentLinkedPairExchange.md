# Exchange for irreducible constituents of linked pairs

`KPMultisegmentOrdering.HasSocleExchange` says that a representation embeds
in a product of the segment socles in the reversed order or in a product
of an ordering with larger sum of squared degrees. The products have the
same prescribed central character.

`KPMultisegmentOrdering.hasSocleExchange_of_weaklyPrecedes_pair` assumes
`KPSegmentSocleHeadStatement`, `KPOneBlockProductStatement`, and
`KPTwoSegmentProductStatement` for the Hilbert-pairing Kazhdan–Patterson
family of `KPMultisegmentClassificationStatement`. It proves the exchange
for an irreducible subquotient of the product of a weakly preceding pair.
The supplied two-segment statement gives length two, so the irreducible
subquotient embeds in the product or is a quotient of it. In the first
case the union and intersection give the larger sum of squared degrees.
In the quotient case choose a nonzero field element \(v\) with normalized
absolute value less than one. The norm in the comparison is the absolute
value of the scalar by which the lift of \(v^n I\) acts on the last cuspidal
member. This norm strictly decreases along weak precedence.
The last weak class of the second segment therefore cannot
appear in the first segment. Such an occurrence would force equality
of the last weak classes and hence of their norms. The quotient then
embeds in the product of the reversed pair by the quotient exchange.

The exchange serves as the local replacement for a linked pair in the
ordering argument for the classification. [Kaplan–Lapid–Zou,
Proposition 7.4 and Theorem 7.5](https://doi.org/10.1090/ert/659)
