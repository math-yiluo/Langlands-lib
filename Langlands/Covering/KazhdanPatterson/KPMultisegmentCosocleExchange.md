# Quotients of an ordered pair of segment heads

`KPMultisegmentOrdering.IsQuotientOfCosocleProduct` expresses that a
representation is a quotient of a product of the segment heads in the
specified order and at the given central character. The theorems below
use the Hilbert-pairing Kazhdan–Patterson family of
`KPMultisegmentClassificationStatement`. Under `KPSegmentSocleHeadStatement`
and `KPOneBlockProductStatement`, a compatible character of a singleton
enumeration gives a segment head at that character. An ascending inducing
tensor gives the head by the segment theorem, and the one-block product
realizes the singleton enumeration.

`KPMultisegmentOrdering.repLength_eq_two_of_isCosocleProduct_pair` identifies
the product of a weakly linked pair with induction from the ordered
two-block Levi and uses `KPTwoSegmentProductStatement` to obtain length two.

`KPMultisegmentOrdering.exists_largerWeight_of_isQuotient_of_pair` assumes
`KPSegmentSocleHeadStatement`, `KPOneBlockProductStatement`, and
`KPTwoSegmentProductStatement`. It applies the head part of Proposition 7.4
to an irreducible quotient of the product of a weakly preceding pair
`a, b`. Weak precedence supplies a representative `E` weakly equivalent
to `a` with `E` preceding `b`. The proof forms the intersection `J` and
union `U` from the supports of `E` and `b`. The replacement ordering is
`[J, U]` when the intersection is nonempty and `[U]` when it is empty.
The small-centre scalar-product identities preserve compatibility with the
same outer character. Every irreducible quotient of the original product
is isomorphic to its head, which the proposition identifies with the
replacement product. The union has degree larger than each original
degree and the total degree stays fixed, so the sum of squared degrees increases.

[Kaplan–Lapid–Zou, Propositions 7.2 and 7.4 and Theorem 7.5](https://doi.org/10.1090/ert/659)
