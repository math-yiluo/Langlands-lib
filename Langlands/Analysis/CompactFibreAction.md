# A second action on the compact picture

Let $P,K$ be subgroups of $G$ with $K$ compact. Use the compact induction space of `CompactInductionAction`, the closure in $L^2(K,F)$ of continuous sections satisfying left covariance for a representation $\tau$ of $P\cap K$. Suppose a second group $D$ acts by bounded linear operators $\sigma(d)$ on $F$ commuting with $\tau$.

`compactFibreAction` is the action of $D$ on this space by applying $\sigma(d)$ pointwise. On continuous sections the commutation relation preserves covariance. Bounded postcomposition on $L^2$ then preserves the closure. The almost everywhere formula gives both the group law and preservation of norms when the fibre action is isometric.

`continuous_compactFibreAction` treats a family of such actions $\rho_x$ evaluated at group elements $s(x)$. Joint continuity in $(x,v)$ of $\rho_x(s(x))v$ gives continuity on each continuous section by compactness of $K$ and continuity of the map to $L^2$. The uniform isometry bound extends joint continuity to every vector of the compact picture.

`compactFibreAction_commute` applies when $G=PK$ and the $G$ action is realized by right translation on full covariant sections as in `exists_compactInductionAction`. If $\sigma(d)$ commutes with the inducing action of $P$, the full section for the transformed compact section agrees with $\sigma(d)$ applied to the original full section. Indeed they agree on $K$ and covariance determines their values on $PK$. Translating gives commutation on the dense space of sections and continuity gives it on the closure.
