# The mixed twisted trace from cuspidal reversal

This is a reduction of the single-block case of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Proposition 4.5.1, printed p. 94.
`mixedIrreducibleTrace_of_reversal` proves `MixedRectangleReductionStatement`.
Its two hypotheses are `CuspidalReversalStatement` for
paired lists and `RectangleQuotientsStatement` for ordinary general linear
group representations.

For a single block \(\varphi_0\boxtimes S_2\), `shape_rectangles` identifies
the labels of the given Arthur rows as \(a(2,a)^\rho\) and \(a(a,2)^\rho\).
Apply the rectangle hypothesis to get a list \(W\) of length \(2a\), an
ordinary quotient onto each ordered model from \(I(W)\) and
\(I(W^{\mathrm{rev}})\), respectively, and the spanning property also for
the map onto the swapped head. The pairs of reflected real exponents in
this list give both the pinned pairing and the sign \((-1)^a\) by
`RowContext.word_pairs`.

The reversal hypothesis now gives operators on the inductions and the
comparison in degree \(2a-1\). By `ArthurNormalized.quotient_action` both
operators descend to the given Arthur actions. The spanning property for
the swapped head makes every map from the reversed induction to that head
compatible with these actions. Use `mixedOrdinarySwap` to identify the
ordinary Aubert image up to sign. Applying `comparison_of_quotient` to the
support supplied by \(W\) proves `RowContext.rectangle_terminal`.

Finally the nonzero map on the terminal quotient resolves the swapped
irreducible representation by `resolves_comp`. The signed trace formula
`alternating_signed` cancels the orientation comparison's factor
\((-1)^{2a-1}\) against the Euler sign, leaving `MixedCross.sign`.
The terms above the support degree vanish, so `TraceDiagram.truncate`
extends this equality to the alternating trace through degree \(N-1\)
for every Haar measure and Schwartz–Bruhat test function in the statement.
