# One presentation on each of two parameter fibers

`MixedTailRealizationStatement` is a conditional reduction for the first embedding of [AGIKMS, §7.6 step (c), p. 132](https://arxiv.org/abs/2410.13504v3) using the even argument of Theorem C.4.4(2), pp. 175–176. It concerns the tempered parameter after stripping the selected block and the tempered parameter `afterEven` reached by the shortened inductions. These are distinct roles even when their parameters agree.

Fix a chain $C$ at $\varphi$, a component selection system on a scope $\Omega$, a Jacquet tower with support geometry for the chosen cuspidal line, and the segment heads, columns and charts of `MixedSegmentTail`. Write $A=Z.A$ and $R=Z.B$ for the full and interior induction operators. Take one occurrence $b$ in scope with $\varphi=\varphi_b+m[\rho,d]$, and one occurrence $\tau$ in scope with parameter `afterEven`. The following data are needed just once.

* A full `MixedSegmentTail.Presentation` over $b$ inserts two copies of $(\rho,d)$.
* A `MixedTailInduction.Target` at $\tau$ gives the listed second Levi, the standard family on its inducing packet, agreement with the positive columns $I$, infinitesimal weights and tempered coverage, and MVW exchange with induction of the rest $Y$.

Assume the segment and induction implications in the signature, including their named prerequisites. For any $b',\tau'$ in scope with the corresponding two parameters, any occurrence $z$ and any $l\ge 0$ satisfying

$$[z]\le A[b'],\qquad R^l[b']=[\tau'], $$

there is a `MixedTailModels.Standard` at $\tau'$ with `MixedTailModels.Induction` for $z,R,l$. Here brackets mean single atoms at the occurrence codes. The first condition allows other constituents of the full induction. The second requires exactly one atom with multiplicity one. No equality between $z$ and a fixed packet member is needed. In the even application $m=2+2l$, but this reduction uses only the displayed links and the two parameter identities. The field, cuspidal and representation carriers used for the inductions are in universe zero.
