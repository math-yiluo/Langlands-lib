# Realizing two Arthur parameters by centered strings

`MixedPairStringsStatement` asks for the ordinary representation data needed to use
[`NormalizedArthurStatement`](../TwistedGL/NormalizedArthurStatement.md) for two blocks.
Its source is the construction of the Levi standard module in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, §3.3, pp. 67–68 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Fix a full local correspondence for $E$ and the additive character and self-dual
measure used in `unitaryStringRows`. Let $P,Q$ be representations of positive ranks
$a,b$ with $a+b=N$. Each corresponds in the sense of `MixedOperators.HasParameter`
to the sum of the associated Artin parameters of a finite family of A-parameters.
Individual members may have rank zero. The conclusion asks for `Strings` on the
shape $(a,b)$ and discrete series for their summands such that each **given**
representation is an irreducible unitarizable quotient of its row of weight blocks.
The statement concerns the underlying representations and imposes no twist or
self-duality hypothesis.

To see the origin of the condition, write each direct sum as a sum of irreducible
$\phi_j\boxtimes S_{d_j}$ with $\phi_j$ bounded on the Weil group. Each $\phi_j$
corresponds to a discrete series $\tau_j$. The weights of the Arthur factor supply
copies of $\tau_j$ at the real exponents $(d_j-1)/2-k$ for $0\le k<d_j$.
Reversing the order of these weights leaves the multiset unchanged. At a fixed
weight, `Strings.weightBlocks` takes the normalized product of all contributing
copies. `Strings.rowWeights` lists the distinct weights in decreasing order.
The corresponding standard module has the label obtained by summing the centered
strings of segments. Identifying this label with the one from `HasParameter`
identifies the prescribed representation with the product of the Speh quotients.
[`unitaryStringRows`](../TwistedGL/UnitaryStringRowsProof.md) supplies unitarizability
and the quotient maps for that product. This module states the realization without
choosing maps or identifying the individual summands in its conclusion.
