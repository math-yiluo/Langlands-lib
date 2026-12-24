# Comparing systems of chosen lifts

This module derives a stabilizer criterion for the section maps and the
localization square of Kaletha, *Global rigid inner forms*, §3.7, Lemmas
3.7.1–2 (pp. 45–46). It isolates the orbit calculation common to changes
of splitting field and changes of the set of base places.

A `PlaceSystem` over $V$ consists of a group set $X$ with one orbit over
each $v\in V$ and a distinguished point $a_v$ in that orbit. Given another
such system with points $a'_{v'}$ and a base map $b:V\to V'$, `Compatible`
requires that for each element stabilizing $a_v$ there be an element
stabilizing $a'_{b(v)}$ with the same action on the larger coefficient
group. A lift in the sense of `IsLift` respects the distinguished points
and commutes with translation up to the kernel of this action.

Choose $g_x$ with $x=g_xa_v$, taking the identity when $x=a_v$. Define
$s(x)=g_xa'_{b(v)}$. To compare $s(\sigma x)$ with $\sigma s(x)$,
write $r=g_{\sigma x}$ and $g=\sigma g_x$. Then $r^{-1}g$ stabilizes
$a_v$. If $\tau$ is its replacement in the new stabilizer, $r\tau g^{-1}$
acts trivially on coefficients and takes $\sigma s(x)$ to $s(\sigma x)$.
This proves `Compatible.isLift`.

Any two lifts send $x$ into the same orbit of the coefficient kernel,
since both commute with $g_x$ up to this kernel and they agree at $a_v$.
`IsLift.transition_eq` deduces independence on the rigid quotient using
`shriek_eq`. The maps also compose. If $b$ is injective, the lift reflects
membership in a given orbit, since equality of base places after applying
$b$ implies equality beforehand. The locality hypotheses of
`localize_shriek` follow, giving `IsLift.localize_transition`.
