# Block sizes for a diagonal action

This module develops the linear algebra used to choose a cutoff on torus fibres in `TorusProfileCutoff`. The construction comes from the flag obtained by ordering the absolute values of the weights. It measures the image of the unit ball on each successive quotient of that flag.

## A profile with a translation law

Let $I$ be finite and give $E^I$ the maximum norm over a normed field. A `Frame` consists of an action $M$ of a group $\Gamma$, real weights $\lambda_i$ on a subgroup $T$, and height estimates with a constant $C>0$. The action satisfies

$$
|(M(t)w)_i|=e^{\lambda_i(t)}|w_i|,\qquad
\|M(g)w\|\le e^{h(g)+C}\|w\|.
$$

The remaining estimate bounds $h(t)$ by $B+C$ whenever $|\lambda_i(t)|\le B$ for every $i$. Applying the first identity to a coordinate vector and using the group law proves additivity of the weights.

For an order parameter $d\in\mathbb R^I$, group indices with equal $d_i$ into blocks. Write $S_g=M(g)\{v:\|v\|\le1\}$. Membership is tested by applying $M(g^{-1})$. Define

$$
r_i(S)=\sup\{|w_j|: w\in S,\ w_l=0\text{ if } d_l>d_i,\ d_j=d_i\},
\qquad p_i(g)=\log r_i(S_g).
$$

These are `size` and `Frame.profile`. The upper bound on $M(g)$ bounds the supremum. For the lower bound take $v=M(g^{-1})e_i$ and a coordinate $j$ with $|v_j|=\|v\|>0$. Then $v_j^{-1} e_i\in S_g$ witnesses a size at least $e^{-h(g^{-1})-C}$. This argument works even when the real bound itself is outside the value group. Thus

$$
-h(g^{-1})-C\le p_i(g)\le h(g)+C.
$$

Assume that $d_i=d_j$ implies $\lambda_i=\lambda_j$ on $T$. The action of $t$ preserves the vanishing conditions and scales all coordinates in the block by the same absolute value. Applying this to $t$ and $t^{-1}$ gives `Frame.profile_mul`, namely $p(tg)=\lambda(t)+p(g)$.

## Stability under small changes

Now suppose that $E$ is ultrametric. A linear map $k$ is `Small` when $\|kv-v\|<\|v\|$ for every nonzero $v$. It preserves the norm, and each coordinate attaining the norm retains its absolute value. The same smallness holds for the linear map that takes the higher coordinates from $kv$ and the remaining ones from $v$. This map is injective by norm preservation and surjective by finite dimensionality. Consequently `Small.solve` lets us prescribe these mixed coordinates while preserving the norm.

The lemma `size_image` considers a bounded set $S$ containing zero and closed under addition. Suppose $0\le a\le b$, $a<r_i(S)$, lower coordinates are bounded by $a$, and coordinates in the block are bounded by $b$. Suppose also that $S$ contains every vector of norm at most $b$ supported in the higher coordinates. Then $r_i(kS)=r_i(S)$.

* If $w\in S$ and $kw$ has zero higher coordinates, the case $\|w\|\le a$ contributes at most $a$. Otherwise the norm must be attained in the block, since lower coordinates are too small and any maximal higher coordinate would persist in $kw$. Hence $\|w\|\le b$. Zeroing the higher coordinates of $w$ leaves it in $S$, so the size of $S$ bounds the contribution of $kw$.
* Conversely, let $w\in S$ have zero higher coordinates and $\|w\|>a$. Its norm is at most $b$. Solve for $v$ agreeing with $w$ in the block and below, with $kv$ zero above. The difference $v-w$ is supported above and has norm at most $b$, so $v\in S$. A coordinate of the block attains the same norm in $kv$. Taking suprema and using $a<r_i(S)$ gives the reverse inequality.

For `Frame.profile_small` take $S=S_{tg}$ and $B>0$ bounding both $h(g)+C$ and $h(g^{-1})+C$. Suppose $\lambda_j(t)-\lambda_i(t)>4B$ whenever $d_j>d_i$. Use

$$
a=e^{\lambda_i(t)-2B},\qquad b=e^{\lambda_i(t)+B}.
$$

The profile bounds and the coordinate estimates give the strict lower bound for the size and the two upper bounds on coordinates. Applying $M(t^{-1})$ to a vector supported above with norm at most $b$ gives norm at most $e^{-B}$, which suffices for membership in $S_g$. Thus every small $M(k)$ satisfies $p(ktg)=p(tg)$ under these gap conditions.
