# Initial Lie charts for matched pinned groups

`Langlands.Endoscopy.Weighted.Facet.pinnedInitial` proves
`PinnedInitialStatement` from `FacetInitial`. Let `C` and `E` be the two
pinned data over local fields with common finite residue field $k$. Assume
`C.Matched E b` for the given bijection $b$ of simple roots,
`WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`.

The proof applies `pinnedInitial_of_pieces`. First, `pinnedExpansion` gives
one system of words $w$ and expansions $e$ of `C` and $e'$ of `E` using
those words. Their simple root identifications satisfy `e'.b = e.b.trans b`.
Thus `pinnedTransport` applies to this very pair and gives a single
`t : Transport R k` realized by both charts. In particular the charts agree
on the character action, the root permutation, and the valuation shifts and
initial coefficients of the root multipliers. Each chart retains its given
group, pinning and conjugator.

Finally, `pinnedWeight` applies to each realization separately, once in
each local field universe. To state both conclusions, take $H$ to be either
`C` or `E`, write $L_H$ for `H.L.weight`, and $\rho_H(\sigma)$ for
`(H.p.galoisAction σ).weightEquiv`. Let $\sigma$ realize the tame operator
$\tau$ on this side. Suppose that after inverse affine base change the
correction $g_H^{-1}\sigma(g_H)$ factors as the image of a torus point
times the ordered product of the pinned simple lifts along a list $a$.
Writing $W_H(a)$ for `simpleWord H.p.toSplitPinning a`, we obtain
$$
 L_H\bigl(t.\mathrm{weight}\,\tau\,\chi\bigr)
 = W_H(a)\cdot\rho_H(\sigma)\bigl(L_H(\chi)\bigr)
 \qquad (\chi\in D.X).
$$
The torus factor acts trivially by conjugation on the torus, so the Weyl
word acts after the pinned Galois action. The formula holds for every such
factorization on either side, including choices made independently of the
paired products used to construct $t$.
