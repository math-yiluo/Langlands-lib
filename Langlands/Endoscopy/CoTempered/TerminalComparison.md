# Full-group endomorphisms through the connected comparison

This is an internal consequence of the model in `AubertComparisonStatement` for
`AubertModel.FullEndomorphisms` in `SummandPair`. It addresses the component issue in
applying the comparison of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Appendix B, §§B.2–B.5.

Let $\sigma$ denote the tempered induction, $\rho$ the other induction, and $F$ a
functor on smooth representations of the full group. The intended $F$ is the full
signed terminal functor at the degree of the support. `TerminalComparison` identifies
$F(\sigma)$ on restriction with the connected dual of the restriction of $\sigma$.
The identification must be natural for the endomorphisms coming from the full group.
Composing with the given `M.ι` defines `comparison`, written $c$ below. The proof of
`square` cancels the inverse pair in `dualMap` and uses this naturality to show
$$cF(f)=(\iota D(f|_H)\iota^{-1})c.$$

Suppose the image of `M.restrict` contains the chosen index-two subgroup $K$, and
$\chi$ is a character trivial on $K$. The condition
$$c F(\sigma)(\epsilon)=\chi(\epsilon)\rho(\epsilon)c$$
then makes $c$ an actual full-group equivalence onto $\chi\otimes\rho$ by
`intertwines_of_component`. With a projection $p$ exchanged with its complement by
$E=F(\sigma)(\epsilon)$, `outside_of_support` proves the condition from its restriction
to the range of $p$. Expand $x=px+EpEx$ and use both involution identities. This
works with the projection `TerminalData.mapSupport`, and needs no irreducibility of
the restriction.

`fullEndomorphisms` conjugates $F(f)$ by an equivalence with underlying map $c$ and
uses `untwistIntertwining` to cancel the common character. The resulting map has the
required restriction by `square`. Stability of the connected subcategory under
retracts is a separate hypothesis. The component and support criteria specialize this
argument. These results require the indicated comparison data and do not identify an
individual summand of $\chi\otimes\rho$ with a summand of $\rho$.
