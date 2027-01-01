# Signs and orders for two transported parameters

`LateCutFactorsStatement` gives the two scalar identities for an ordered
product lift in `LateLowerLifts`. It compares the product coefficients
in Arthur, *The Endoscopic Classification of Representations*, §4.4,
pp. 192–196, in particular the expression preceding Lemma 4.4.1, and
Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, §5.6, (5.6.19)–(5.6.24), with their expressions
in the block coordinates of `LateBlockOrbits` and `LateSplitSign`.

Let $s,l,r$ be the ambient and two lower families of distinct global blocks.
Map each family into a common system of cuspidal labels by its own
`Late.CuspidalEmbedding`, which can include the twist of the embedding.
Assume that the ambient multiset is the sum of the two lower multisets
after these maps. The two `CutSide` hypotheses concern the given allowed
cut $t$ and the three sets of pair factors. A matching embedded block must
have the designated bit, zero on the left and one on the right. For any
two distinct blocks on the same side, the global pair root number must
agree with the one for their ambient matches.

The component order `cutOrder t` is then the product of the lower component
orders with kinds $k$ and `minusKind k`. The parity character applied to
`splitParity` equals the product of the lower `blockSign` values. Each
`blockSign` evaluates the pair-factor form at its own Arthur vector.
This is the epsilon value there under `PairFactors.Signs`, by
`PairFactors.Signs.epsilon_mk`. The result concerns the sign before the
ambient translation by the Arthur element. It assumes no equality of
root numbers across the two different sides.
