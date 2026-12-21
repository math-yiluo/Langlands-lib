# Paired positions of the leading centralizer

Let $G$ have chart $C$ with absolute roots $R$, and let a geometric change inside a subsystem give a chart $A$ of the same group. Suppose $A$ restricts to a chart of $H$ via $j$, with roots $T$ and with torus containing a maximal split torus of $H$.

`LeadingOrbit A H j z x d Z` requires $j$ to represent the centralizer of $z$. In $A$, the rational element $z$ has toral coordinates $Z_0$. The total rational element $x$ is conjugate by a geometric element of $H$ to the vector with toral coordinates $Z_0+X_0$. Here $Z_0,X_0$ satisfy `LeadingPair` for $R,d,Z$. Thus the choice of split directions in $H$ need not put $x$ in the chart torus.

`LeadingPositionsStatement` assumes these data over two fields, with $T=\mathrm{remainingRoots}(R,Z)$, paired geometric transporters in the subsystem and a common normalization by words. Let $t,s,u$ be the common transports for the original ambient charts, the changed ambient charts and their restrictions to the centralizers, respectively. The original position $v$ is admissible for $t$ at depth $d$, and the compact models there have a common residual action and use full fixers. Assume the Waldspurger prime bound for an upper bound on character rank.

The assertion supplies finite lists of rational representatives in the two fields on the **same** index set. In each field the double cosets $j(H(F))nK_v$ are pairwise disjoint and cover every $y$ with $\operatorname{Ad}(y^{-1})x$ in the lattice at $(v,d)$. For each index there is a common position $w$ admissible for $s$ at depth $d$ and an additive map

$$
 \tau\colon \operatorname{gr}_{u,w,d}\longrightarrow\operatorname{gr}_{t,v,d}.
$$

`LeadingMove` specifies three properties of each representative $n$.

1. It takes $v$ to $w$ across the geometric change, including the rational character displacements.
2. The map $\operatorname{Ad}(n^{-1})\circ dj$ has exact lattice pullback and induces $\tau$ on reductions.
3. The preimage under $j$ of $nK_v n^{-1}$ is exactly the full fixer at $w$ in $H(F)$.

This is the geometric input for Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, pp. 1805–1806, formula (13), using the position comparison in *Endoscopie et changement de caractéristique* (preprint), §§5.1–5.2, pp. 48–50. The lattice condition on the total element motivates the geometric centralizer move in `LeadingAbsoluteStatement`. Once rational positions are matched, the fixer identity records the subgroup whose Haar mass divides the integral over the corresponding piece. Finiteness can be tested on the orbit of the leading lift $z$, since this vector lies in the depth $d$ lattice at each of the centralizer positions.
