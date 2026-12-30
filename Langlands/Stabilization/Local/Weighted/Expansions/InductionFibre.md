# Translated evaluation on smooth induction

`InductionFibreStatement` gives the common function-space argument in
Mœglin–Waldspurger, vol. 1, III.2.4, formula (4) on p. 330 and formula
(7) on p. 332. It applies to a continuous homomorphism $i:G\to H$ of
topological groups with $H=P i(G)$, where $P$ is closed and $P\backslash H$
is compact. Both groups are $\sigma$-compact and $H$ is locally compact
Hausdorff.

Use smooth induction with left covariance and right translations. The
inducing actions $\tau$ on $W$ and $\sigma_j$ on $V_j$ include any
normalizing characters. Assume $\tau$ is smooth. For a finite family of
translates $t_j=p_j i(s_j)$ take $Q_j=i^{-1}(t_j^{-1}Pt_j)$ and linear
maps $\epsilon_j:W\to V_j$. Require
$$
\epsilon_j\tau(a)=\sigma_j(q)\epsilon_j
\quad\text{when } t_j i(q)=a t_j,\qquad
W\longrightarrow\prod_j V_j,\quad
z\longmapsto(\epsilon_j\tau(p_j)z)_j
\quad\text{bijective}.
$$
Then there is a unique linear equivalence from the ambient induction to the
product of the smaller inductions given by
$$
(R f)_j(g)=\epsilon_j f(t_j i(g)).
$$
It intertwines the right $G$-actions. The finite product realizes the
finite direct sum without choosing bases.

In (4) the translates are the powers of $\gamma$, and the coordinate map
is evaluation at the identity on the inducing space for the larger Levi.
In (7) all translates are the identity and the maps are the constituent
projections. The statement separates the hypotheses on these coefficient
spaces from the induction argument. It does not assert the decomposition
of the inducing representation or the compatibility of normalized
intertwining operators.
