# The inner presentation after removing the mixed block

This is an internal case distinction for the proof of Lemma 7.6.1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §7.6, p. 134. It uses the chain of §7.2 and the standard representation conventions of §1.2. `innerAlternative` assumes a pair of smaller mixed keys, case (c), fixed original labels, `StandardRange` and `MixedPresentationStatement`.

`remainder` keeps the discrete blocks of the replacement's tempered base and omits the single mixed block. `InnerPresentation` records a one-block presentation over precisely this remainder. It retains the distinguished GL block, the two rank changes, purity of the residual parameter and the full multiset with the two extra copies.

For a nonempty remainder, `mixedReplacement` gives the parity conditions used in the determinant formula. Purity of the hatted parameter gives good type for each retained block. The omitted block contributes the power $2(d-1)$ of a character whose square is one over the base field. Removing it therefore preserves the determinant and lowers the degree by $2(d-1)\dim\rho$. Positivity of the retained degree allows `MixedPresentationStatement` to construct the required presentation.

For an empty remainder, `innerKeys` and `InnerKeys.alternatives` give the presentation or the split orthogonal plane over degree zero. In the latter case the retained GL block is a line, so `length_one` also gives original Arthur length one. If $d<t$, the persistence assertion of `mixedReplacement` puts the bottom block back in the empty base. Thus $t=d$. If $d>2$, case (c) requires a predecessor of length $d-2$. The balance identity puts it among the removed blocks, which now all have length $d$. This is impossible, so both endpoints equal two.
