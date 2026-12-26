# Matching the occurrences of the smaller mixed keys

The packet comparison in AGIKMS §7.6, case (c), uses the distinguished
GL flip for each of two smaller parameters related by exchange of the
special linear factors. `MixedAllMove.AllMoveStatement` is an internal
construction on the presentations `P.p` and `P.q` of `MixedKeys.Pair`.
It works on occurrence vectors before imposing relations between
isomorphic summands.

Assume `StandardRange`, good type for the original distinguished GL block,
and that `I.flip` carries good blocks at `P.x` to good blocks there and
preserves block dimension. The statement gives `Nonempty (Data P)`.
`ofCatalog` specializes it to the tensor catalog when `I.flip` is
`M.exchange`, using `M.exchangesAt` and `M.exchange_dim`.

The data give an equivalence `index` from the good occurrences at `P.x`
to those at `P.y` that exchanges the block labels and matches the two
inserted occurrences according to their Boolean tags. The groups agree.
Pullback along `index` gives an additive equivalence `move` in the reverse
direction preserving the additive determinant. At every vector `s`, the
minus and plus multisets for `move s` map under `I.flip` to the respective
multisets for `s`. These are the multisets before endoscopic twisting.

Evaluating a coordinate vector on the reindexed occurrences proves
`Data.coordinate` by injectivity. On the first inserted occurrence this
gives `Data.generator`, the equation for the marked GL generator. The
statement allows repeated residual labels, including a label equal to
the inserted one.
