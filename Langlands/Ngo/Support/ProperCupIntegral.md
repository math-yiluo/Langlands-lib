# Integration on the compact direct image over a point

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117, the smooth trace of the action becomes a cap product after compact direct image and Künneth. `ProperCupIntegralStatement` computes the compact direct image step for an arbitrary smooth proper map between proper schemes.

Let $K$ have positive characteristic different from the prime $\ell$. Write $a_W:W\to\operatorname{Spec}K$ for a structure map and use $\overline{\mathbf Q}_\ell$ coefficients. Let $q:Z\to Y$ be smooth of relative dimension $d$ and proper, with $Y,Z$ proper over $K$. Fix a trivialization $t:T=\mathbf1_Z(d)[2d]\simeq\mathbf1_Z[2d]$ and an additive integral $I$ satisfying `IsCupIntegral` for $q,d,t$.

For $k=2d+m$ and $x:\mathbf1_Z\to\mathbf1_Z[k]$, form the composite
$$
\mathbf1_Z\xrightarrow{x}\mathbf1_Z[k]\simeq\mathbf1_Z[2d][m]\xrightarrow{t^{-1}[m]}T[m].
$$
Moving the last shift to the source and using proper adjunction produces `traceCupClass`, a map $b_t(x):\mathbf1[-m]\to a_{Z!}T$. For the degree $k$ inclusion $\iota_k$ into the total cup ring, the statement gives a degree $m$ class $y$ on $Y$ satisfying $I(\iota_k x)=\iota_m y$. Its `properCupClass` is the composite
$$
\mathbf1[-m]\xrightarrow{b_t(x)} a_{Z!}T\simeq a_{Y!}q_!T
\xrightarrow{a_{Y!}\operatorname{Tr}_q} a_{Y!}\mathbf1_Y.
$$
The compatibility follows by transposing the class first along $q$ and then along $a_Y$, using the composition comparison for proper adjunctions. It requires the specified trivialization and does not assert existence of such a choice over arbitrary $K$.
