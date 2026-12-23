# Splitting off one infinite place from the Jordan idèle measure

Write $I$ for the idèles of $F$, $I^1$ for the norm-one idèles and $j:F_w^\times\to I$ for the inclusion at an infinite place $w$. The map `jordanArchProduct` is the continuous homomorphism
$$
q:I^1\times F_w^\times\longrightarrow I,\qquad (u,z)\longmapsto u j(z).
$$
Its norm is $\|z\|^{m_w}$ for the multiplicity $m_w$. For surjectivity, choose the positive real $z=\exp(\log|t|/m_w)$ inside $F_w$ and take $u=tj(z)^{-1}$. The kernel is closed and lies over the unit sphere with $u=j(z)^{-1}$. Compactness of this sphere and closedness of $I^1$ give a compact kernel. The open mapping theorem for sigma-compact groups now gives openness. The compact-kernel properness theorem therefore applies, and pushing Haar measure forward along $q$ gives Haar measure.

Let $\mu$ and $\nu$ be Haar measures on $I$ and $I^1$ respectively, and $\sigma$ an additive Haar measure on $F_w$. Write $\tau$ for its pullback to the units and $q_t(u,z)=tq(u,z)$. The conclusion `exists_jordanIdeleMeasure_archProduct` is that a single $c>0$ works for all $t\in I$ in
$$
|x|\,d\mu(x)= c |t|\,(q_t)_*(\nu\times\tau).
$$
Indeed, use `jordanArchHaar` to choose $\eta$ on the units with $|j(z)|\,d\eta(z)=d\tau(z)$. Uniqueness of Haar measure up to scale and translation invariance give $\mu=c(q_t)_*(\nu\times\eta)$. The density $|x|$ then pulls back to $|t|\,|j(z)|$, supplying the claimed formula. The free translate allows the logarithmic norm threshold to be placed at the local unit sphere.
