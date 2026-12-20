# Inversion and the smooth trace on a group fibre

Let $K$ be a separably closed field of prime characteristic different from
the prime $\ell$. Let $G$ be a proper group scheme over $K$, smooth of
relative dimension $d$. Use the $\overline{\mathbb Q}_\ell$-algebra
structure on its total cup ring given by `cupScalar`. Choose any
trivialization of $\mathbf 1_G(d)[2d]$ as $\mathbf 1_G[2d]$ and write
$T$ for `cupTrace` with this choice. Let $j$ denote inversion in $G$.

`GroupCupTraceStatement` assumes an algebra isomorphism
$\bigwedge H_c^1(G)\simeq H^*(G)$ taking each generator to the ordinary
class given by proper comparison. These classes are assumed primitive,
meaning that for the two projections $p,q$ of a product over the point,
$(pq)^*v=p^*v+q^*v$ where $pq$ uses the group law. The product can be any
separated finite type realization of that pullback.

Take any basis of $H_c^1(G)$ indexed by a finite linearly ordered set $I$
of cardinality $2d$. Write $B_s$ for the image of the ordered exterior
monomial for $s\subseteq I$, and $x_s$ for the corresponding coefficient
of $x$. The conclusion gives $T(B_I)\ne0$ and $j^*B_s=(-1)^{|s|}B_s$.
There is a basis $(a_i)_{i\in I}$ of $H_c^{2d-1}(G)$ such that its images
$y_i$ under proper comparison satisfy
$$
T(y_i x)=-x_{\{i\}},\qquad T(y_i j^*x)=x_{\{i\}}
$$
for every $x$ in the total cup ring.

This calculation is derived for the cap product of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§7.4.1–7.4.3, pp. 117–118.
The sign accounts for inverse translation when the action map is written
as a change of variables followed by a projection. The basis uses the
untwisted compactly supported group. The twist $(d)$ enters the trace via
the specified trivialization. The statement concerns the group fibre alone.
