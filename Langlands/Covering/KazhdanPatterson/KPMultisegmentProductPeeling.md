# Isolating a segment factor of an ordered product

A list permutation of the presentations matches their finite indices.
Fix a coherent choice of segment representations with irreducible
products of weakly unlinked pairs, and assume `KPProductCalculus`,
`KPProductCommutationProperty` and `KPWeakLinkOrientation`. In
positive degree, a product of a pairwise weakly unlinked enumeration
also realizes the permuted list at the prescribed ambient character.
If the permuted list consists of two positive-degree pieces with
irreducible chosen products, regrouping realizes the original product
in both orders of those two representations at that character.

For a coherent choice and `KPProductCalculus`, the one-segment
enumeration has the chosen segment representation itself as an
ordered product at its central character. Normalized induction
along the one-block shape gives this realization.

`KPSegmentEndpoint.HasSplitMaps` requires an embedding from the chosen
representation of a nonsingleton segment into an `IsKPInducedProduct`
of its chosen endpoint singleton and chosen truncation, and a quotient
from an `IsKPInducedProduct` in the reverse order. The two products
have the same central character as the chosen segment representation.
Given `KPProductCalculus` for the
cover family, the reversed head realization of segment socles gives
these maps for the initial endpoint. The reversed socle realization
of segment cosocles gives the maps for the final endpoint.

Permutation and regrouping use Kaplan, Lapid, and Zou, Proposition
5.2(4)–(5). The one-segment realization uses Remark 4.9, p. 1066,
for the one-term tensor at its own character, with normalized
induction from the whole group. The split maps use the segment
realizations in Proposition 7.2. Isolating a singleton and
its truncation is the step used in Lapid and Mínguez, *On parabolic
induction on inner forms*, Appendix A, proof of Lemma A.7, manuscript
pp. 49–50.
