# Recovering transitions from puncture frames

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.2–3.3
(pp. 41–42) and §4.15 (pp. 84–85), the local modification includes
an identification over the punctured disc. The following calculation
relates this identification to a frame as used in the loop description.
It works for any two maps $i:K\to U$ and $j:K\to D$ over a common
scheme $S$. In the application $K$ is the puncture, $U$ the open
complement and $D$ the disc.

Let $G/S$ be flat and locally of finite presentation. Choose a point $p$
over $i$ of a left $G$-torsor $I$ on $U$. For any torsor $P$ on $D$,
`transitionEquiv` identifies arrows $i^*I\to j^*P$ in the torsor
groupoid with points of $P$ over $j$. First trivialize $i^*I$ by $p$,
then evaluate the resulting trivialization of $j^*P$ at the unit.
`restrictionPoint` uses the pullback property to turn this section into
a point over $j$. Its inverse is `punctureLift`. The unit evaluates
to the chosen point, so `transitionEquiv_apply` identifies the resulting
point with `through`, transport along the original transition.

For a $G$-space $Z$ take quotient objects $A$ on $U$ and $B$ on $D$,
with a chosen point $s$ of the underlying torsor of $A$ over $i$.
`Matches` asks that the value of the field of $B$ at a proposed point
$t$ agree with that of $A$ at $s$, after projection to $Z$ and the
canonical change of leg. `pairTransitionEquiv` identifies quotient
object arrows $i^*A\to j^*B$ with precisely the points satisfying
this equation. The proof applies `QuotientObject.sectionIsoEquiv`
on $K$ and projects the two restricted fields via `restrict_fst`.
The resulting point is again `through` by `pairTransitionEquiv_apply`.
This calculation assumes only the chosen point on the reference torsor.
It gives no assertion of existence of an integral extension of a field.
