# A common comparison for the operator and the summands

Suppose `J` is a `FullComparison` between the old induction \(A\) and
the chosen opposite induction \(X\), with full isomorphism
\(j:T(A)\simeq X\) for the signed terminal functor \(T\).
`changeModels` transports this comparison to other isomorphic models.
In `images` the old model is pulled back along a continuous group
isomorphism, as in the passage from tempered to original coordinates.

Fix a character \(\chi\) trivial on the identity component and a full
isomorphism \(p:X\simeq\chi\otimes X\). In the exchanged cases of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix B.3, the support model
of the opposite induction provides `Support.twistBy` for either choice
of \(\chi\). For the trivial character one can always use the identity
on vectors.

`corrected` uses \(p\circ j\) on the target and the original natural
identification with connected duality on the source. Naturality holds
on arbitrary full intertwiners with a common character. Conjugating a
map between two twists by the same character gives a map on the
untwisted representations. With faithfulness of the finite-length
connected action, `correctedModel_fullEndomorphisms` gives
`FullEndomorphisms` for this choice of comparison.

For a splitting `S` of the old induction, `summand_rank` embeds each
old irreducible model into the restriction of \(A\) using its given
identification and the inclusion in `S`. Injectivity follows by
applying the projection. Consequently the total rank test suffices.
`part` uses `Assignment` on each label with the same \(\chi\), allowing
both exchanged and stable restrictions. The new labels must be the
assigned duals, including any prescribed permutation.

`images` applies \(T\) followed by twisting by \(\chi^{-1}\) to the
whole representation and to the inclusion ranges. This gives
`DualImages` with the assigned full actions. `images_total` proves
that its total map on vectors is precisely the comparison from
`correctedTerminal`, hence uses the same normalization as the
operator model.
