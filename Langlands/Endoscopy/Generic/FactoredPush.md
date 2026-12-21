# Twisted push from two subgroup factors

`FactoredPushStatement` connects the two lifts of `LatticeQuotientStatement`
with `PolarizedPushStatement`. The factorization models the character on
the positive and nonpositive subgroups of Varma, *On descent and the generic
packet conjecture*, Remarks 5.25–5.26 and Lemma 5.28(a–b), pp. 141–143.
This criterion uses compact intertwiners as in `CompactStabilityStatement`.

Use Hausdorff topological groups $G,H$ and Borel Haar measures $\mu,\nu$,
with $\mu$ also right invariant. Assume `IsTwistedPush` and `TwistedFibers`
with continuous involution $\theta$, fixed homomorphism $\iota:H\to G$,
set $V\subseteq H$, push $P$ and density $\delta>0$. Let $J$ be a compact
open subgroup, $C,c$ compact types on $G,H$, and $a$ fixed by $\theta$.
Suppose $\iota^{-1}J=K_c\subseteq V$ and $\mu(K_C)=\delta\mu(J)$.

Write $x_g=aga^{-1}$ for $g\in J$. Assume $K_C\subseteq x(J)$, and a
homomorphism $p:J\to R\times S$ to finite groups with $p(g)=1$ exactly when
$x_g\in K_C$. Suppose $x_g\theta(x_g)^{-1}\in K_C$ and $|R|^2\delta=\tau$.
Each element of the first and second axes must have a lift with $x_g$ in
$U$ and $Q$ respectively, where $U,Q$ are subgroups of $G$ preserved by
$\theta$. The type $C$ factors along $U,Q$ with character $\chi$ on $U$
preserved by $\theta$ and trivial character on $Q$. Whenever $x_g\in U$
intertwines $C$, assume $x_g\in K_C$.

Finally, conjugation by $a$ takes $\iota(K_c)$ into $K_C$ and pulls
$\eta_C$ back to $\eta_c$. Require $\eta_C$ to be trivial on
$[x_g,a\iota(m)a^{-1}]$ and $[x_g,[x_h,k]]$ whenever these belong to
$K_C$, for $g,h\in J$, $m\in K_c$ and $k\in K_C$.

Then $C$ is invariant under $\theta$, $d=\sqrt{\tau}/\sqrt{\delta}>0$,
and a Schwartz–Bruhat test $v$ on $G$ satisfies

$$d\int_G v\,d\mu=1,\qquad P(v,c.f)(y)=C.f(ay\theta(a)^{-1}).$$

The commutator and first-factor intertwining conditions require separate
verification in an application to a particular lattice.
