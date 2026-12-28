# An endpoint projection and induction in stages

`MixedEndpointStagesStatement` is an internal step for the negative induction in [AGIKMS, §7.6, step (c)](https://arxiv.org/abs/2410.13504v3). It separates the linear endpoint calculation from the passage to representations of the classical group.

Let $A$ be the parabolic model of a full induction, with Levi coordinates in $N\times M$. Let $P$ and $Q$ be successive table parabolics, with Levi coordinates in $\mathrm{GL}_n\times J$ and $\mathrm{GL}_m\times M$ respectively. Here the group symbols denote their groups of points. Write $p$ for the projection from $P$ to its Levi coordinates. Fix linear representations $\theta$ of $N$, $\rho$ of $\mathrm{GL}_n$ and $Y$ of $\mathrm{GL}_m$, the latter two smooth. The table parabolics and general linear groups are over the indicated local field.

`Projection` requires a subgroup $R\leq A\cap P$ equal inside $P$ to the preimage of $\mathrm{GL}_n\times Q$. The half modulus of $P$ must come from a smooth character $\chi$ of its Levi. On $R$, the two projections to $M$ agree. Finally there is a nonzero linear map $f$ from the space of $\theta$ to that of $\rho\otimes Y$. For $z\in R$ write $p(z)=(x,q)$, write $(y,h)$ for the Levi coordinates of $q$ and $(a,h)$ for the coordinates from $A$. The required identity is

$$
f(\delta_A^{1/2}(z)\theta(a)v)=
\chi(x,q)\delta_Q^{1/2}(q)(\rho(x)\otimes Y(y))f(v).
$$

Assume continuity of the projection of $P$ and compactness of the quotient by $Q$. For each irreducible smooth $\tau$ of $M$ with $\theta\boxtimes\tau$ irreducible, a nonzero intertwiner from a smooth $\pi$ to normalized induction from $A$ of $\theta\boxtimes\tau$ gives a nonzero intertwiner from $\pi$ to normalized induction from $P$ of $\rho\boxtimes\operatorname{Ind}_{Q}(Y\boxtimes\tau)$, with normalized inner induction. No irreducibility of the inner induction is assumed. The assertion is conditional on the indicated refinement and linear endpoint map.
