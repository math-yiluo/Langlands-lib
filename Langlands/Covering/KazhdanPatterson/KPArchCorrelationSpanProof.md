# Factoring tests through a finite cover of a unit group

`kpArchCorrelationSpan` proves `KPArchCorrelationSpanStatement` for a finite covering homomorphism $q:G\to A^\times$ and an inversion-invariant Haar measure $\mu$ on $G$.

## Smooth transport

On an open set where $q$ gives a homeomorphism onto an open subset of the units, its inverse is smooth. Indeed, on the open subtype the composite of the inverse with $q$ is just the inclusion. Apply `kpArchMatrixChart` and then `contMDiffAt_subtype_iff`. The same smoothness criterion applied to the identity gives smoothness of $q$ itself. In either direction, a compact test supported inside the domain can be transported and extended by zero. The image of its topological support is compact, and it contains the support of the extended test. This proves smoothness near the boundary as well.

## Local factorization

Fix $x\in G$ and an open sheet $U$ at $x$. Choose a neighborhood $T$ of $1$ in an identity sheet and an open neighborhood $V\subset U$ of $x$ with $TV\subset U$. Transport a test supported in $V$ to the unit group. The pushforward $q_*\mu$ is Haar since the open surjection with finite kernel is proper. Apply `exists_eq_sum_gardingKernelConvolution_units` for this measure with the prescribed neighborhood $q(T)$. Lift each pair of factors $\phi,\psi$ to tests $F,P$ supported in $T,V$, respectively.

For $u\in U$ and $y\in T$, the integrand $F(y)P(y^{-1}u)$ agrees with the pullback of $\phi(z)\psi(z^{-1}q(u))$ at $z=q(y)$. If the second factor downstairs is nonzero, some $v\in V$ satisfies $q(yv)=q(u)$. Both $yv$ and $u$ lie in $U$, so $yv=u$. This accounts also for the case $y^{-1}u\notin V$.

For arbitrary $y\in G$, summing the lifted integrand at $ky$ over $k\in\ker q$ gives the pullback of the base integrand. Over $q(T)$ there is exactly one such translate in $T$, and off $q(T)$ both sides vanish. Left invariance then gives
$$
(\phi *_{q_*\mu}\psi)(q(u))=|\ker q|\,(F *_\mu P)(u).
$$
Off $U$, both the original test and each lifted convolution vanish. This yields a finite convolution expansion on the whole group of the original test supported in $V$.

## Polarization and localization

Set $s(y)=\overline{F(y^{-1})}$ and $t=P$. Inversion invariance makes $F *_\mu P$ the mixed correlation of $s,t$. Writing $C$ for `kpManifoldCorrelation`, the mixed correlation equals
$$
\tfrac14\big(C(s+t)-C(s-t)-i(C(s+it)-C(s-it))\big).
$$
Thus every test supported inside $V$ belongs to the stated span. Finally, a smooth partition of unity subordinate to these neighborhoods gives a finite sum on each compact support, proving the result for all tests.
