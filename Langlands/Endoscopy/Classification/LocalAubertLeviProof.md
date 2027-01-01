# Principal twisted transfer and Aubert duality from the Levi inputs

`PacketTable.principalXu` in `LocalAubertLeviProof` proves
`PacketTable.PrincipalXuStatement` from `LocalAubertLevi`. For every finite
virtual character `v` transferring to `Y.transport.inputTrace`, the twisted
sum `Y.cuts` agrees on matching tests with the realization of the dual of `v`
on the connected component. All six hypotheses on `L : PrincipalLevis Y`
remain inputs.

The proof applies `Transfers.principalAubert_of_expansion` from
[LocalAubertXu](LocalAubertXu.md) to the cut complex `Y`. The cited formulas
are from B. Xu, Canad. J. Math. 69 (2017), Appendix A, pp. 946–948.

## From cuts to a sum over parabolics

`GLComparison.cuts` sums over cuts of degree `x.G.degree` satisfying
`reflect t = t`. The unsigned summand is definitionally `Y.cutTerm t f`,
including the transported measure and the pullback of the test function.
`Finset.sum_subtype` replaces the filtered sum by the sum over all elements
of the subtype of stable cuts. Each sign remains $(-1)$ raised to the number
of positions `j ∈ t` with `j ≤ roots x.G.degree j`. This gives `hT`.

## Expanding a single stable cut

Fix a stable cut `t`, a character `v` as above and a matching pair `(f,h)`.
`TwistedInduction` evaluates `Y.cutTerm t.val f` as the twisted Jacquet
character at `L.twistedConstant t f`. For every `w : L.Weyl t`, `Descent`
provides a matching test `L.constant (L.target t w) h` on the corresponding
Levi. Applying `Jacquet` to this family and the transfer hypothesis on `v`
gives the sum of the Jacquet characters at these tests, as in the identity
following Xu's diagram (A.2) on p. 947.

Inside the sum, `Induction` in reverse identifies each term with the
realization of `L.indJac (L.target t w) v` at `h.val`. This proves `hterm`.
Regrouping by `L.target` now uses `Signs` for `hsign` (Proposition A.1,
equation (A.3) on p. 948) and `Dual J` for `hJ`, with signs $(-1)^{\mathrm{rank}(m)}$.
The conclusion is exactly `D.PrincipalAubert x J Y.transport.inputTrace Y.cuts`.
