# Twisting a scheme by an étale torsor

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §1.3.1–3, pp. 10–11, twists the pinned split group and its spaces by
an étale torsor under its outer automorphism group. The definitions here give
the coordinate description of this operation for any discrete group $D$ and
any scheme $X$. They do not impose a finiteness condition on $D$ or require
its order to be invertible.

`EtaleRightTorsor X D` uses a sheaf of sets on the big étale site of $X$.
The right action on sections over $T$ is by locally constant functions
$T\to D$. Any two sections differ by a unique such function. An étale cover
of $X$ admits sections on each member. In `trivial` the sheaf consists of the
locally constant functions themselves. Its sheaf property follows by identifying
them with continuous maps into the discrete space and restricting fpqc descent.
`EtaleRightTorsor.pullback` restricts the sheaf along composition of structure
maps. The pullback of the given cover supplies local sections.

For a left action $a$ of $D$ on an $X$-scheme $Y$, `TwistedSpace ρ a` consists
of an $X$-scheme and coordinate bijections on points over all tests equipped
with a section $s$ of $ρ$. The charts $x\mapsto[s,x]$ are natural and satisfy
$$[sd,x]=[s,a(d)x].$$
The equation is stated for constant $d$. For locally constant $d$ the same
rule applies on each open fibre by naturality. The rule gives the convention
for the contracted product without a choice of a trivializing cover.

`TwistedSpace.pullback` transports the charts by the slice adjunction.
Over the domain of a section, its restrictions to all further tests yield a
natural isomorphism. Yoneda gives `TwistedSpace.chartIso` from the pullback
of $Y$ to that of the twisted scheme. The lemma `chartIso_apply` identifies
its effect on points. `IsTwistOf` expresses that a morphism agrees with a
given map in every frame. The module proves stability under pullback and the
commutative square with the two scheme charts.

`AffineTwistStatement` asserts that for every affine morphism $Y\to X$ with
such an action, there exists a twisted space whose structure morphism is
affine. This is the affine descent assertion underlying the construction in
§1.3. It is stated here without a proof.
