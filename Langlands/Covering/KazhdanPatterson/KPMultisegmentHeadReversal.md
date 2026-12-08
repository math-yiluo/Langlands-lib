# Reversal and exchange for products of segment heads

`KPMultisegmentOrdering.FirstClassesAvoidLaterMembers` requires the weak
class of the first member of each segment to be absent from every later
segment. For the Hilbert-pairing Kazhdan–Patterson family and a
positive-rank ordering satisfying this condition, assume
`KPOneBlockProductStatement`. An irreducible subrepresentation of the head
product at a fixed central character is a quotient of a head product for
the reversed ordering at that character.

The proof uses the singleton head products to identify the weak cuspidal
supports of the inducing factors. The first-class condition gives Jacquet
tail avoidance and forces support matrices to be diagonal. The standard
and opposite inductions therefore have the required Jacquet multiplicities
one, and the opposite induction has an irreducible quotient isomorphic to
the given irreducible subrepresentation of the standard induction.
Reindexing the product of small-centre scalar values realizes the reversed
metaplectic tensor at the same central character. The reversed product
formula identifies its induction with the opposite induction.

For a weakly preceding pair, the first-member scalar norms give the
separation condition. Under `KPSegmentSocleHeadStatement`,
`KPOneBlockProductStatement`, and `KPTwoSegmentProductStatement`, the head
product of the pair has length two. An irreducible subquotient that embeds
in it is a quotient of the reversed product by the result above. An
irreducible subquotient that is a quotient of it is also a quotient of the
product for the intersection followed by the union, with an empty
intersection omitted. These are formed using a weakly equivalent
representative of the first segment that precedes the second. The latter
ordering has strictly larger sum of squared degrees.
`KPMultisegmentOrdering.HasCosocleExchange` expresses these two possibilities
with the same outer central character in both cases.

[Kaplan–Lapid–Zou, Proposition 5.2(3), Lemma 5.8, Proposition 7.4, and Theorem 7.5](https://doi.org/10.1090/ert/659)
