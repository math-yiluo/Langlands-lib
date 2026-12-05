# Transport of weighted transfer matching

The matching relation of Henniart and Herb, *Automorphic Induction for
GL(n) (over Local Nonarchimedean Fields)* (1995), §3.6, printed p. 141, compares the
ordinary orbital integral on the upper group with the weighted orbital
integral times the transfer factor on the lower group. This module
proves its change-of-variables property for
`AreWeightedTransferMatching`. The two topological group isomorphisms
must intertwine the embeddings and send the relevant regular elements
to regular elements. The ambient measures on the target groups
are the pushforwards of the given measures, and the character and
transfer factor are pulled back.

The proof transports the centralizer and left coset measures by their
induced isomorphisms. The commuting square for the embeddings and
functoriality of measure pushforward preserve the requirement that the
centralizer measures have the same image in the lower group. Compatible
quotient measures remain compatible. The ordinary and weighted
orbital integral change-of-variables results then give the claimed
matching, including when the weight is nontrivial on the centralizer
and both weighted orbital integrals are zero.
