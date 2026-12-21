# Co-tempered negative factors of a mixed parameter

The negative endoscopic side in AGIKMS §7.6 can fall within the
co-tempered comparison of Theorem 5.4.1 even when the ambient parameters
are mixed. `Transfers.Negative` records the Aubert row of the target
negative key and its alignment with the source negative key at a specified
pair of representatives. It includes the duality, packet and sign
hypotheses used by `Side.mixedFactor`. `Negative.ofFamily` extracts the
row and the packet identities from a common Aubert family, given the
degree bound and co-temperedness on that side.

`Negative.factor` applies the comparison to the two chosen endoscopic
packets, including their twists. `Negative.beta` removes the twist from
the sign by the invariance of the pair count. The result is the sign of
the target multiset of negative blocks.

For a mixed comparison using this factor, `neg_zero` computes the sign
at zero. An additive equivalence sends zero to zero, so the multiset is
empty and the pair count vanishes. At a representative giving a single
negative block, `neg_singleton` uses `Side.mixedFactor_singleton` to
identify the sign with that of the swapped general linear representation.
This requires a change of Weil coordinates respecting the involution and
identifying the block's infinitesimal classes. The two computations concern
the specified negative field. The positive field and transfer identity of
the ambient mixed comparison are independent inputs.
