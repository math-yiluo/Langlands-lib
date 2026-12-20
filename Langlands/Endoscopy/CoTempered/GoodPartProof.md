# Transport along deletion of pairs

`goodPart` proves [GoodPartStatement](GoodPart.md), the component and occurrence comparison for Lemma 7.1.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin. The argument uses the two presentations, realizations of their occurrence splittings and the bijectivity of the target ambient pairing.

## Good generators

In a decomposition `P`, filtering the block multiset by the good-type test gives the multiset of the indexed good blocks. Indeed, `P.other` excludes both halves of the bad part, while `P.good` retains every indexed summand. For `DeletesBad B x y` the same test works at both keys and excludes the removed multiset. Consequently the two multisets of good blocks coincide. Additivity of the sum of dimensions also gives the inequality of standard degrees.

Counting each block in the two good multisets gives equal cardinalities for the fibers of the two label maps. `Equiv.ofFiberEquiv` assembles bijections of those fibers into a reindexing $t$ from the indices at $y$ to those at $x$. Its image is the whole family, so [BlockInclusion.of_full](../Packet/ComponentInclusion.md) gives an injection of the full component quotients. Projection along $t$ is injective on the groups of representatives since $t$ is surjective. Projection after padding is the identity, hence padding after projection is also the identity. This makes the quotient map surjective by lifting representatives. The resulting additive equivalence takes each generator to the corresponding one, and generators of equal blocks coincide.

## Occurrences

Pulling the original occurrence's character back along this equivalence gives a character at $y$. Surjectivity of the pairing there supplies an occurrence. Any other occurrence with the same values on matching generators has the same character by [GoodFamily.addChar_ext](../Packet/CharacterExtension.md), since $t$ finds a match for every generator. Injectivity of the pairing then identifies the occurrences.

For `GoodPart p q`, every block of the new residual parameter has good type, so its bad part is empty. Both levels remove exactly the old residual bad multiset and its conjugate dual. At the ambient level the retained GL block and its conjugate dual agree across the two presentations, regardless of their type. Use the equivalence `matchOcc` of the second induction to recover the unique marked summand from the transported ambient occurrence. The two `Realizes` hypotheses identify the inducing signs with the ambient signs on padded generators, and `keeps` identifies their labels. This proves the simultaneous compatibility of inducing and ambient signs.
