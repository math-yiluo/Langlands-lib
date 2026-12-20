# Base change for a shifted integral

The trace along an action in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§7.4.1–7.4.3, pp. 117–118, motivates this categorical lemma.
For a proper group one can compare the action with the group projection
by base change. The lemma identifies which compatibilities suffice for
such a comparison on the shifted endomorphism rings.

Consider adjunctions $F:C\rightleftarrows D:R$ and
$F':C'\rightleftarrows D':R'$ between preadditive categories with additive
integer shifts. Let $U:C\to C'$ and $V:D\to D'$ be additive. The four
functors $F,F',U,V$ commute with shifts. Fix a shift-compatible comparison
$\beta:F'U\simeq VF$ and a natural transformation $\delta:UR\to R'V$.
Write $\eta,\eta'$ for the units. Take isomorphisms
$e:FA\simeq B$, $e':F'A'\simeq B'$, $f:UA\simeq A'$, $g:VB\simeq B'$,
$r:VT\simeq T'$ and $t:T\simeq B[n]$. For maps $\tau:RT\to A$ and
$\tau':R'T'\to A'$, assume

$$g\circ V(e)\circ\beta_A=e'\circ F'(f),\qquad
\delta_{FP}\circ U(\eta_P)=R'(\beta_P)\circ\eta'_{UP}\quad(P\in C),$$
$$\tau'\circ R'(r)\circ\delta_T=f\circ U(\tau).$$

`pullTraceShift` identifies $T'$ with $B'[n]$ by following $r^{-1}$
with $V(t)$, the shift comparison of $V$, and $g[n]$.
`ShiftedIntegralBaseChangeStatement` says that for any integrals $I,I'$
satisfying `IsShiftedIntegral` with the given and transported shifts,
respectively, one has

$$I'\big(\operatorname{map}(V,g)(x)\big)=\operatorname{map}(U,f)(I(x))$$

for every shifted endomorphism class $x$ at $B$. No invertibility
assumption on $\delta$ is needed.
