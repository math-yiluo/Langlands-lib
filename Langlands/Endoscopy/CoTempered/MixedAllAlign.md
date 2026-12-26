# Matching the two ordered endoscopic factors

`MixedAllAlign.AllAlignStatement` gives the comparison of twisted sides
needed in the good-type calculation of AGIKMS §7.6, case (c), especially
Lemma 7.6.2. This is a derived statement combining the occurrence map
with the packet table's choices of endoscopic factors.

Fix `T : MixedAllMove.Data P` for the smaller mixed pair. Assume
`MixedAllRange.AllRangeStatement`, the range of the original key,
the local packet input, `StandardRange` and packet coordinates. Use a
tensor catalog whose exchange is the given block permutation, with
`CommonTwist` and `WeilChoices` at the smaller ambient index. The first
condition gives one Weil character for twisting every block by a given
admissible character. The second requires the kind of each side group
and its twist to depend on the ordered sign and the Weil trace of the
corresponding multiset before twisting.

`Aligned T G` includes the bounds and singleton facts of `MixedAllRange`.
For every vector `s` at `P.y`, compare the chosen side `p` at `P.x` and
`T.move s` with the same ordered side `q` at `P.y` and `s`. For both
signs, `Matched` gives equality of group indices and of twists, and
identifies the blocks of the actual twisted keys by exchange. For every
`d : B.Swap p.key` it gives `q.key = d.original`. The last conclusion is
conditional on the existence of that swap.

`Aligned.principal` selects both positive ECR1 assertions. At the
distinguished negative singleton the range result supplies
co-temperedness, so the Aubert family supplies the swap.
`Aligned.singleton` uses its key equation in `Facts.singleton`, given
the family, common comparison conditions, assignment and star identity.
This construction imposes no co-temperedness condition on the entire
smaller mixed key.
