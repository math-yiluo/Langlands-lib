# Computing the smooth action trace in product coordinates

`Langlands.Ngo.Support.CupCapStatement` is a pointwise cohomology calculation
for the cap product in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), p. 117, §7.4.2. It concerns a smooth proper
group scheme $G$ of pure dimension $d$ over a separably closed field of
positive characteristic different from $\ell$. The scheme $X$ on which it
acts may be any separated finite type scheme over the field. We use ordinary
cup cohomology and choose a trivialization $t$ identifying the Tate source on
$G$ with the shift by $2d$.

Write $p,q$ for the projections from a product $Z$ and $m$ for the action.
The statement asserts that $(p,m)$ is also a product square and that $m$ is
smooth proper of relative dimension $d$. It gives a comparison of Tate
sources compatible with smooth trace and an integral $J$ along $m$ for the
transported trivialization, in the sense of `IsCupIntegral`.
For every finite expansion

$$m^*x=\sum_i p^*B_i\,q^*D_i$$

and every group class $w$, the integral satisfies

$$J(p^*w\,q^*x)=\sum_i \operatorname{Tr}_{G,t}(w\,j^*B_i)\,D_i,$$

where $j$ is inversion on $G$ and scalars act by `cupScalar`. The formula is
derived by evaluating the expansion at $(g^{-1},gx)$ and integrating in the
coordinates $(g,gx)$. In particular, the ordering of the two group classes
is fixed even for odd degrees. The statement computes the trace on external
products. It does not assert a relative derived Künneth comparison or treat
nonproper groups.
