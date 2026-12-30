# The standard family for shortened tails with a full pair occurrence

The [standard family and induction data](../MixedTailModels.md) give [models for actual occurrences](MixedBounded.md).

`PairOccurrence.MixedTailModelsStatement` is an internal reduction for the even predecessor in [AGIKMS, §7.6, step (c)](https://arxiv.org/abs/2410.13504v3). It supplies `PairOccurrence.MixedBounded.Models` on a component selection system. The hypotheses include the Jacquet tower, the dimension formula for occurrences and an original member with the prescribed parameter.

Consider the multiplicity $m=2+2l$. The input is required for each two-copy member and base member such that the former occurs in the full pair induction from the latter and their two induction powers produce the original and shortened members, with the indicated block counts and parameters. Take a single `Standard` family indexed by the packet of that shortened member. Its positive columns agree with the given operator. We assume the output group family and degree, infinitesimal characters of the standard factors, positive block lengths and coverage of tempered factors. The negative representations in the same family satisfy MVW exchange and exclude tempered subrepresentations.

`Induction` supplies one Levi step, reciprocity for a singleton Jacquet module of the two-copy member, preservation of injections, realization of the shortened induction power on singleton outputs and reordering at the chosen shortened member.

The conclusion determines both Jacquet support groups along every route of the prescribed lengths. It gives the standard module, negative representation and head decomposition for **every** member of the shortened parameter. The other factors of each positive column are supported on occurrences with the shortened parameter enlarged by lengths $d$ and $d-2$ on the specified line. The zero length is omitted when $d=2$. The local representation comparisons remain hypotheses.
