# Splitting the smooth trace along a section

Let $\ell$ be prime and let $K$ be a field of prime characteristic different
from $\ell$. Let $X$ and $S$ be separated schemes of finite type over $K$.
Suppose $p:X\to S$ is smooth of relative dimension $d\in\mathbb N$ and
$s:S\to X$ is a morphism over $K$ with $p\circ s=\mathrm{id}_S$.

`Langlands.Geometry.SmoothTraceSectionStatement` asserts that in the bounded
constructible category with $\overline{\mathbb Q}_\ell$ coefficients on $S$
there exists a morphism
$$
\sigma:\mathbf 1_S\longrightarrow Rp_!\mathbf 1_X(d)[2d]
\qquad\text{with}\qquad
\operatorname{Tr}_p\circ\sigma=\mathrm{id}_{\mathbf 1_S}.
$$
Here `AlgebraicGeometry.ProEtale.CondensedRing.trace` uses smooth purity to
identify the twisted and shifted unit with $p^!\mathbf 1_S$, then applies the
counit after $Rp_!$.

This is an auxiliary consequence of adjunction for the trace in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§7.4.1–7.4.3, pp. 117–118.
For a smooth group the identity section supplies $s$. The source of the
trace is then the group homology complex with the normalization of §7.4.1.
The splitting does not require properness or connected fibres.
