# Recovering one local weighted identity by cancellation

This is a derived implementation of the passage from the comparison on
sets of places to the local equation in Halleck-Dubé, §16, Definition 16.5
and Theorem 16.6 (p. 152), using the splitting and cancellation of
Lemmas 16.14–16.15 (pp. 154–155).

For a standard local datum `L` and parameter `b`, `PeelBlocks.original`
uses the local Lie family `L.U` with the character `L.character b` on
the retained block. At the top Levi, `topRow` uses the prescribed
`L.Ui i` with trivial character on the restricted parameter for each
reachable row `i`. Inside a proper Levi, `LowerRow` supplies an induced
datum, an integral local model and a local Lie family. The removed
blocks for all these rows are measured Levi blocks supplied separately.

`PeelBlocks.family` chooses the appropriate row at each admitting Levi.
`family_top` first identifies the whole row at the top, then evaluates
its retained block by `leviBlock_value_top`. For `PeelBlocks.equation`,
`block_splits` gives ordinary splitting of the original family, and
`InducedBlockFamily.ordinary` gives ordinary splitting for all admitted
rows. These use the local descent results built into the Levi blocks.
The agreement of the two restrictions with the smaller row's top
integrals is the hypothesis `InducedBlockFamily.Compatible`.

The proof applies `LocalData.equation_of_peeling` to these splittings
and the retained values. It assumes that the original and endoscopic
values agree for every Levi on both the whole and the removed places,
and that the removed original block has nonzero value at the bottom.
The conclusion is `L.Equation b`.
