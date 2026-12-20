# Fixed vectors in the fibre of an $L^2$ model

Let $\sigma$ be an action of a group $U$ on a complex Hilbert space $F$ by bounded linear maps. Write $W$ for its closed fixed subspace and $P_W$ for the orthogonal projection onto $W$. A commuting action $\rho$ restricts to $W$ by `fixedFibreAction`. If $\rho$ acts by isometries, the inverse operators are adjoints and also preserve $W$. Thus $P_W$ intertwines $\rho$ and its restriction by `fixedFibreAction_intertwine`.

For a complete subspace $H\subseteq L^2(X,F)$, suppose $\tau$ acts on $H$ by $\sigma$ pointwise almost everywhere for each group element and section. The map $J$ in `fixedFibreProjection` applies $P_W$ to values, landing in $L^2(X,W)$. The return map $R$ of `fixedFibreReturn` applies the inclusion of $W$ and then projects orthogonally onto $H$. These maps allow estimates for an induced family at a given level to use the smaller fibre $W$.

* If both actions are isometric, `fixedFibreProjection_fixed` gives $J P_{H^U}=J$. Indeed $J\tau(u)=J$ by the fibre projection identity in `RestrictedTensor.Projection`. Consequently the adjoint of $J$ has image in $H^U$, giving the claim by orthogonality.
* If $U$ is separable and the orbit maps of $\sigma$ are continuous, `fixedFibreReturn_projection` gives $RJw=w$ for $w\in H^U$. Take a countable dense sequence in $U$. Outside a single null set the section values are fixed by every element of this sequence, hence by all of $U$ by continuity. Projection to $W$ followed by inclusion recovers the section almost everywhere, and projection onto $H$ then fixes it.
