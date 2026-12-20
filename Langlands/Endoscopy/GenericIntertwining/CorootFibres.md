# Restricting the returning coroots to dual Levi weights

`CorootFibresStatement` is the finite-set calculation underlying the
grouping of absolute coroots by weights in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1, pp. 153–155
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Take additive abelian groups $T,I$, a finite positive system $P$ in $T$
and three additive restriction maps $r,s,t:T\to I$. For each restriction
$r$ put $Q_r=r(P)\setminus\{0\}$. Require that each of $P,Q_r,Q_s,Q_t$
is disjoint from its negative. The two steps have additive maps $a,b$ on
$T$ and $u,v$ on $I$, respectively. They satisfy

* $a,b$ take $P\cup(-P)$ into itself,
* $sa=ur$ and $tb=vs$,
* $u$ is nonzero on $Q_r$ and $v$ is nonzero on $Q_s$,
* $a$ takes positive coroots of restriction zero under $r$ to positive
  coroots.

The last condition models preservation of the positive source Levi
system. There is no need for the corresponding condition on $b$ in this
calculation.

Then $u$ and $v$ take the corresponding signed restricted systems into
the next ones. Put
\[
 D=\{\alpha\in P:-a\alpha\in P,\ ba\alpha\in P\},\qquad
 B=\{\beta\in Q_r:-u\beta\in Q_s,\ vu\beta\in Q_t\}.
\]
The image $r(D)$ equals $B$, and for each $\beta\in B$ the whole fibre
of $r$ in $P$ lies in $D$. Every injective additive endomorphism of $T$
that preserves the signed coroot set and leaves $r$ unchanged permutes
this fibre. This last assertion allows one to test invariance of the
fibre under Levi and diagram symmetries.

The grouping here uses equality with $\beta$ for each weight in the
adjoint decomposition. The phrase “positive multiple” in the definition
of $R_\beta$ in the paper would give overlapping sets if applied to
every weight in a system containing both $\beta$ and $2\beta$. The exact
fibres separate these weight spaces. Grouping along a ray for a reduced
relative root in the rank-one calculation is a different operation.
