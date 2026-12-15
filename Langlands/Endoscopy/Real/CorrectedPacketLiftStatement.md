# The correction of a disconnected packet lift

Kaletha–Mezo (arXiv:2605.06922v1), §5.2, pp. 35–36, first pair the
representations given by Lemma 5.2.1 with labels via Corollary 5.2.4.
After Lemma 5.2.5 the representation paired with a fixed label is twisted
by $\epsilon_{\widetilde G}$ of §4.6. This module states a derived
comparison of that operation with the stable sum of (6.1.1), p. 38,
used for AGIKMS (arXiv:2410.13504v3), Appendix E.1.

Let $D\xrightarrow{p} C\xrightarrow{q} A$ be group maps with $p$ onto.
Take a finite family of connected representations $\pi_k$ of $G$ and
characters $\eta_k$ of $\ker q$. For the pullback of each $\eta_k$ to
$\ker(qp)$ suppose given a lift $R_k$ satisfying `IsSeparatedPacketLift`.
In particular the representatives of $G\rtimes A$ are irreducible and
unitary, contain $\pi_k$ on restriction, separate extension labels and
respect twists up to continuous equivalence.

For any character $\epsilon$ of $A$, `correctedLift` assigns to a label
$\rho$ extending $\eta_k$ the representative

$$
R'_k(\rho)=R_k\bigl(((\epsilon\circ q)\rho)\circ p\bigr).
$$

`CorrectedPacketLiftStatement` asserts `HasCorrectedLift` at every index.
Thus $R'_k$ satisfies the same four properties, and it is equivalent at
$\rho$ to $R_k(\rho\circ p)$ tensored by the pullback of $\epsilon$.
It also asserts an equivalence of the two `HasStableCosetSum` predicates.
For any $r\in D$ set $a=q(p(r))^{-1}$. The original sum has value $z$ at
$r$ if and only if the corrected one has value $\epsilon(a)z$ at $p(r)$,
using the same test and integration data on a subgroup of $G$.

Indeed inflation and translation by a character identify the label fibres.
At corresponding choices the same operator acts in the same Hilbert space.
The old label contributes $\epsilon(q(p(r)))\rho(p(r))$ and the new label
contributes $\rho(p(r))$. Their ratio in the order new over old is exactly
$\epsilon(a)$. This argument also explains why simultaneous twisting of
both factors at a fixed normalization leaves the paired evaluation unchanged.
The equivalence concerns values whenever the trace predicates hold. It
neither constructs the initial correspondence nor establishes transfer or
the Whittaker normalization theorem.
