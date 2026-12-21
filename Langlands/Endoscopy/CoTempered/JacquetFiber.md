# Derivative images over the empty parameter

`Setting.LastStep` describes a full derivative at length two taking the inducing member to an occurrence with empty parameter. The distinguished GL block has length one. This construction for [AGIKMS, Lemma 7.1.3, §§7.4–7.5 and Theorem C.4.3, pp. 122–125, 129–132 and 174–175](https://arxiv.org/abs/2410.13504v3) uses the derivative criterion at full multiplicity.

The formula for the derivative parameter shows that filtering away the length-two block leaves the empty multiset. The GL line was absent from that multiset of inducing blocks before deletion as well, by parity. For each summand, restriction identifies its sign at the deleted generator with the inducing sign. Thus vanishing of its derivative would force the inducing derivative to vanish, contrary to the given occurrence.

`image` chooses the unique output of this derivative for each summand. Its parameter consists of the surviving doubled GL block, and the character on that block agrees with the original tempered character. These characters still separate the indices, since on all original inducing blocks restriction already made the characters equal.

`fiber` builds a new `Setting` indexed by the original summands, with these derivative images, corrected pairings, and the original predicate on indices. `inputs` transfers the two distinct indices from the odd empty branch of the original setting. There is no upper neighbor and the lower chain has zero steps. This gives the abstract sign comparison data. Identification of a particular image with the dual of the distinguished residual representation is a separate assertion.
