# Correcting a section on the simple dual root groups

`PinningCorrectionStatement` gives the simple root calculation of Kaletha,
*Covers of reductive groups and functoriality*, pp. 45–46, Lemma 3.1.2 and
the boundary relation preceding (3.1.3) (`kaletha-covers-2209-14357-v2`,
SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

Let $P$ be a root pairing over $\mathbf Z$ with base $b$ and coroot lattice
ambient group $Y$. The dual torus is modeled by
$\operatorname{Hom}(Y,\mathbf C^\times)$ with a matrix realization $j$.
`simpleValues` evaluates a torus element at the simple coroots of $P$,
the simple roots on the dual side. Their values are the coordinates used
for the adjoint torus. For each simple index $i$ assume an injective
`IsDualRootHom` $U_i$, so conjugation by $j(t)$ multiplies its parameter
by $t(\alpha_i^\vee)$.

Let $W$ act on the simple indices by $\pi$. For a family of matrices
$m_\sigma$, assume that conjugation takes the indicated root homomorphisms
to one another up to signs. In Kaletha this input comes from preservation
of the weak Chevalley system and the choice of an adapted pinning.
`RootMultiplier` records the precise rule with the target index $i$,
$$
m_\sigma U_{\pi(\sigma)^{-1}i}(r)m_\sigma^{-1}
 = U_i(\epsilon_{\sigma,i} r).
$$
The statement asserts uniqueness of these multipliers, their square being
one, and existence of a lift $x_\sigma$ to the dual torus. A cochain $x$
is such a lift exactly when $j(x_\sigma)^{-1}m_\sigma$ acts on the simple
root homomorphisms with all multipliers one. The lift itself need not have
order two.

Whenever $m_\sigma m_\tau=j(z)m_{\sigma\tau}$, the coordinates satisfy
$$
z(\alpha_i^\vee)
 = \epsilon_{\sigma,i}\epsilon_{\tau,\pi(\sigma)^{-1}i}
   \epsilon_{\sigma\tau,i}^{-1}.
$$
Thus the projected factor set is the coboundary of the correction.
Replacing $U_i(r)$ by $U_i(d_i r)$ for signs $d_i$ (`scaleRoots`) changes
the correction by $d_i d_{\pi(\sigma)^{-1}i}^{-1}$, a coboundary.
The calculation is algebraic. It does not construct the Tits section,
establish its preservation of the weak Chevalley system, or impose
continuity on the lifts.
