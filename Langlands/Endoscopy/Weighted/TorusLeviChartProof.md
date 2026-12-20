# Fixed centres and real directions in a common Levi chart

`torusLeviChart` proves `TorusLeviChartStatement D Γ E`, stated in
[TorusLeviChart](TorusLeviChart.md) for J.-L. Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §6.3. The proof only uses lattice and annihilator
calculations. It needs no input about the dual groups beyond the data of the
chart.

Fix a chart $c$ from $M$ to $H$, with isomorphism $u:Y_H\to Y_M$ and stable set
$J$ of simple indices of $H$. Write $\pi_M:Y_D\to Y_M$ and $\pi_H:Y_D\to Y_H$
for the two surjective character maps. Write $P_M$ and $P_H$ for the pinned
fixed centres in the tori of $M$ and $H$. Write $S_J$ for
`standardFixedCenter H.datum H.action J`: the points of the torus of $H$ that
kill the simple coroots in $J$ and are fixed by the action. A point $t$ of a
dual torus is a character of its lattice, and $u^*t=t\circ u$.

## Transport by the chart

`TorusLeviChart.mem_dualCentre_iff` states that a point $\kappa$ of the torus
of $M$ kills all coroots of $M$ exactly when it kills
$u(\check\alpha_j)$ for $j\in J$. A character kills a set exactly when it kills
the subgroup the set generates (`mem_latticeAnnihilator_span`). The chart field
`coroots` states that the two generated subgroups agree.

`TorusLeviChart.fixed_iff` compares the fixed point conditions for one element
$\gamma$. By `dualAction_eq_self_iff`, a point is fixed exactly when it kills
every difference $y-a^{-1}y$. The chart field `equivariant` gives
$u(y-a_H^{-1}y)=u(y)-a_M^{-1}u(y)$. Since $u$ is bijective, $\kappa$ kills the
differences for $M$ exactly when $u^*\kappa$ kills those for $H$.

Together these give `TorusLeviChart.mem_pinned_iff`:
$\kappa\in P_M$ if and only if $u^*\kappa\in S_J$. Because $u^*$ is bijective
with inverse $(u^{-1})^*$, `TorusLeviChart.map_pinned` follows:
$u^*(P_M)=S_J$.

The chart field `common` says $u\circ\pi_H=\pi_M$, so
$\pi_M^*=\pi_H^*\circ u^*$ (`TorusLeviChart.dualProjection_comp`). Hence
`TorusLeviChart.fixed_eq` gives $M.\mathrm{fixed}=\pi_H^*(S_J)$.

## The Levi centre pair

`pinnedFixedCentre_eq_standard_simple` shows $P_H=S_{\Delta}$, where $\Delta$
is the set of simple indices. The inclusion $P_H\subseteq S_\Delta$ is clear.
Conversely, every coroot lies in the integral span of the simple coroots, by
`RootPairing.Base.coroot_mem_span_int` in Mathlib. A point killing the simple
coroots therefore kills every coroot.

The witness for `IsLeviCenterPair` is the datum of $H$, the map $\pi_H$, the
group $\Gamma$ with the action of $H$ and the set $J$. The chart fields
`subset` and `stable` give the conditions on $J$. The two equations are
`TorusLeviChart.fixed_eq` and $H.\mathrm{fixed}=\pi_H^*(P_H)=\pi_H^*(S_\Delta)$.

## The coroot equations

Let $\pi_H(\Phi)$ be the set of coroots of $H$. We show
$\pi_H^*(P_H)=\pi_H^*(S_J)\cap\langle\Phi\rangle^\perp$.

If $\tau\in P_H$, then $\tau\in S_J$. For $\varphi\in\Phi$, $\pi_H(\varphi)$ is
a coroot, so $\tau(\pi_H(\varphi))=1$. Conversely, let $\tau\in S_J$ with
$\pi_H^*\tau$ trivial on $\Phi$. Every coroot of $H$ is some $\pi_H(\varphi)$,
so $\tau$ kills every coroot. Its fixedness comes from $S_J$, so $\tau\in P_H$.

## Real directions

`torusDirections_map_dualProjection` treats a surjection $\pi:Y_D\to Y_H$ and
a subgroup $S$ of the torus of $H$. It shows that the directions of $\pi^*(S)$
are the directions of $S$ composed with $\pi$. Every lattice element in the
kernel of $\pi$ is trivial on $\pi^*(S)$. A direction $v$ of $\pi^*(S)$
therefore vanishes on that kernel. Then $v=w\circ\pi$ for a unique additive
$w$, by `AddMonoidHom.liftOfSurjective`. Each $y$ with $\pi(y)=z$ shows that
$w$ is a direction of $S$. The reverse inclusion is direct.

`standardFixedCenter_eq_latticeAnnihilator` writes $S_J$ as the annihilator of
the span of the action differences and the coroots in $J$.
`pinnedFixedCentre_eq_standard_univ` identifies $P_H$ with $S_I$ for the set
$I$ of all indices. `mem_torusDirections_latticeAnnihilator` in
[RealDualTorusProof](RealDualTorusProof.md) shows that the directions of an
annihilator are the real functionals vanishing on its lattice. By
`mem_torusDirections_span` it is enough that they vanish on a spanning set.
Comparing spanning sets gives `mem_torusDirections_pinned`: a functional $w$ is
a direction of $P_H$ exactly when it is a direction of $S_J$ and vanishes on
every coroot of $H$.

Let $T_M$ be the directions of $P_M$. The first lemma gives the directions of
$M.\mathrm{fixed}$ as $\{w\circ\pi_M : w\in T_M\}$, and the directions of
$H.\mathrm{fixed}$ as $\{w\circ\pi_H : w$ a direction of $P_H\}$. Since
$u^*(P_M)=S_J$, the directions of $S_J$ are $\{w\circ u: w\in T_M\}$.
Composition with $\pi_M$ is injective because $\pi_M$ is surjective.

For the first equation, take $x\in R$. Then $h(x)=w\circ\pi_M$ with $w\in T_M$,
and also $h(x)=r(x)\circ\pi_M$. Injectivity gives $r(x)=w\in T_M$. Conversely,
for $w\in T_M$, $w\circ\pi_M=h(x)$ for some $x\in R$. Then
$r(x)\circ\pi_M=w\circ\pi_M$, so $r(x)=w$.

For the second equation, take $x$ in $R$ with $r(x)$ vanishing on the elements
$u(\check\alpha)$. Then $r(x)\in T_M$, so $r(x)\circ u$ is a direction of
$S_J$ vanishing on every coroot of $H$. Hence it is a direction of $P_H$. Its
composition with $\pi_H$ is $r(x)\circ\pi_M=h(x)$. Conversely, a direction of
$H.\mathrm{fixed}$ has the form $w\circ\pi_H$, where $w=w'\circ u$ for some
$w'\in T_M$ and $w$ vanishes on the coroots of $H$. The first equation gives
$w'=r(x)$ with $x\in R$, and $r(x)(u(\check\alpha))=w(\check\alpha)=0$. So $x$
lies in the cut space, and $h(x)=r(x)\circ\pi_M=w\circ\pi_H$.
