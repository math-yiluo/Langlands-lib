# Ordered choices under a change of Weil coordinates

For the application of the ordered endoscopic comparison in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §1.6(2), p. 22,
and Theorem 5.4.1, pp. 102–103, the special linear factors must be exchanged
consistently in the ambient packet and its ordered factors. The following
criterion is derived from `SwapField`, `FieldExchangeStatement` and the
definition of `AubertFamily.OrderedData`.

`SwapPair` compares the dimension and full Arthur class of one block with
those of another block after the exchange. Transport on the disjoint union
of the Arthur classes is injective. Equality recovers the dimension, then
an intertwiner of the transported representatives. Every original Weil
element is in the image of the inverse coordinate map, so the same matrix
intertwines the original representatives. Since transport commutes with
exchange, `swapPair_iff` follows in both directions, assuming continuity
of the inverse change of coordinates.

For each multiset of blocks, `weilSum_change` compares the traces one
summand at a time by using the same key in the two models. Hence each
choice function for the ordered group kind and character can be reused
by precomposing its trace argument with the change of coordinates.
This part requires no continuity.

`CatalogChoices` requires this choice rule, closure under exchange, and
the prescribed quotient map on corresponding component generators.
Given `FieldExchangeStatement`, packet coordinates, the two models,
continuity of the first model's Weil map at the key, and `CommonTwist`
on that model, `CatalogChoices.field` supplies the twist and choices on
the field model and a single permutation satisfying `ExchangesAt` at
every key and `SwapComponent` at the chosen swap. The forward implication
of `swapPair_iff` gives closure in the field model. The reverse implication
recovers the generator rule for the permutation furnished there.
`OrderedData.of_catalog` combines this with the ordered cuts and comparison
of original orbital rows, which remain hypotheses.
