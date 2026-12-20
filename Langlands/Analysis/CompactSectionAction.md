# Extending a group action from a dense space of sections

Let $V$ carry a linear representation $\rho$ of $G$ and let $L:V\to H$ be a linear map with dense range in a complex Hilbert space. Suppose $\|L\rho(g)v\|=\|Lv\|$. The construction `sectionAction` extends the action to $H$. It allows the initial space of sections to have a seminorm, since every $L\rho(g)$ vanishes on the kernel of $L$.

Apply `LinearMap.extendOfIsometry` to each $L\rho(g)$ along $L$. The identity and multiplication laws agree on the range of $L$, hence on the whole space by continuity. The resulting maps preserve inner products. For a second countable locally compact Hausdorff topological group, continuity of the maps $g\mapsto L\rho(g)v$ implies joint continuity by `TemperedComponent.isContinuousRepresentation_of_dense`, since all the extended maps have operator norm at most one.

This construction serves compact realizations of induced representations where different actions on sections have a common target Hilbert space.
