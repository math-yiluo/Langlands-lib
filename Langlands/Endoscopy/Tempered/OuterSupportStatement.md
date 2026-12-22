# The outer component in a restricted comparison

`OuterSupportStatement` is a conditional application of the scalar
argument of AGIKMS, Appendix D.4, to a component outside the plus
subgroup of an even orthogonal parameter. Remark D.2.2 on pp. 181–182
limits the even orthogonal assertion of D.2.1 to the connected setting.
The additional local hypotheses here are those of `OuterRemovalStatement`
and `FullLocalizationStatement`.

Fix a presented tempered packet row $P$ with the specified word $z$ and
`OuterData`. In particular the normalized operator acts on Whittaker
functionals after translation by the outer involution, and their total
dimension, counted with inducing occurrences, is two. Fix a simultaneous
family $D$ on a finite index set $X$ and $i_0\in X$. Assume its local
`Inputs` and the equality `D.comparison.Summed` on the restricted sum.
The distinguished localization at $i_0$ must satisfy `FullSourceAt` and
`FullTargetAt` for the same group identification and automorphism.

`OuterAuxiliary` requires, at each retained auxiliary finite place,
either a resolution `BlocksAt` with `LocalDetection` on the identity
subgroup or a full source localization of a presented tempered row with
`OuterData`. These alternatives only serve to detect a nonzero operator
value. At infinity the common factors must realize `LeviTests` with
nonempty test spaces and linearly independent traces at each place.
The characters indexing the family must be distinct and covered by
these tests as specified by `LeviTests.Covers`.

The conclusion is the supported packet identity `InducedLabels.Supported`
for $z$ and the equality of the stable value and the operator trace on
every matching pair of the distinguished localization at $i_0$. The
summed identity and the existence of the local models remain hypotheses.
