# Proof of the determinant rule after the Aubert assignment

`Langlands.Endoscopy.CoTempered.swapDeterminant` proves
[`SwapDeterminantStatement`](SwapDeterminant.md) in all nine of its
universes. Fix an Aubert row `X` at the key `x`, Aubert models `M` whose
duality assigns the co-tempered packet of `X`, a block identification `Y`
of the swap, an even orthogonal group with regular Haar measure, and data
`T` of type `SwapDeterminant.Data`. The proof reuses the permutation of
the given tempered action `T.a` and only changes the coordinates in which
it is read.

## Labels

The catalog groups at `x` and at the original key of the swap are equal,
by injectivity of the group index. Transport along an equality of groups
commutes with evaluating a determinant twist on a class, so the label
law of `T.a` becomes
\[
  \mathrm{old}(\sigma b) = t'\,\mathrm{old}(b),
\]
where `σ = T.a.perm`, `old` is the label of the old tempered packet of the
swap and `t' = transported X.swap T.t`. After this rewriting the terminal
comparison `T.pair b` is exactly the hypothesis
`TerminalDeterminant.Pair D (M _) π (t' π)` with `π = old(b)`. The theorem
`terminalDeterminant` of
[`TerminalDeterminantProof`](TerminalDeterminantProof.md), which proves
`TerminalDeterminantStatement`, then gives
\[
  M.\mathrm{dual}(t'\pi) = t'\,M.\mathrm{dual}(\pi).
\]
Since the label of the assigned packet is `M.dual` of the old label, this
is the label law of an action of `t'` on the assigned packet.

## Pairings

The pairing of the assigned packet at a class `q = mkQ s` is the product
of the overlap character at `q` and the old pairing at `q`.
`Swap.Blocks.pairing_mkQ` rewrites the old pairing as the pairing of the
original packet at the padded vector `pad Y.index s`. The weight law of
`T.a` multiplies that pairing by the parity character of the original
determinant of the padded vector. `Swap.Blocks.det` identifies this
determinant with the determinant of `s` at `x`. The overlap character is
common to `b` and `σ b`, so the sign commutes past it and the weight law
holds for the assigned packet.

## The action on the table packet

`AubertRow.Assigned` provides an equivalence `e` from the occurrences of
the assigned packet to the occurrences of the table packet at `x` that
preserves labels and pairings. Conjugating `σ` by `e` gives a permutation
of the table occurrences. The two previous paragraphs, read through `e`,
are its label and weight laws. This proves the first conclusion,
`Nonempty (B.Action x t')`.

## The component representative

For the second conclusion the proof takes the second alternative of
`Tempered.ResidualComponent`. The group is even orthogonal by hypothesis.
`Tempered.residualSpectrum` gives independence of the full characters
and the component tests for a row with regular Haar measure. The action
just built shows that a determinant action exists. The character and
involution are `T.D.character` and `T.D.ε` from the index-two
presentation. The character is `1` on the identity subgroup and `-1`
outside it by `IndexTwo.character_of_mem` and
`IndexTwo.character_of_not_mem`. The involution lies outside the identity
subgroup and squares to `1`. Finally `SwapDeterminant.shift T s` equals
`if s ∈ plus then 1 else T.D.ε` by definition.
