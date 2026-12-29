# Compact normalization before smoothing

This auxiliary calculation concerns lifts for the central test spaces of Arthur, *A stable trace formula I*, §3, pp. 38–39. The aim is to smooth a compact normalization while retaining the exact value of its central integral.

Let $G$ be a locally compact Hausdorff topological group with Borel measure $dg$ finite on compact sets. Let $Z$ be a closed subgroup with regular right invariant Haar measure $dz$. For a compact set $C\subset G$ and a nonnegative real $h\in C_c(G)$ with integral one, `exists_cutoff` chooses $b\in C_c(G,\mathbb R)$ such that

$$
u(x)=\int_G h(t)b(xt)\,dg(t)
$$

is nonnegative and $\int_Z u(zx)\,dz=1$ for every $x\in ZC$. The function $u$ is `smoothCutoff`. The support bound in `cutoff_support` is $(\operatorname{tsupp}b)(\operatorname{tsupp}h)^{-1}$.

For `average_cutoff`, the integrand $h(t)b(zxt)$ has compact support jointly in $z,t$ since $t$ lies in the closed support of $h$ and $z$ lies in the intersection of $Z$ with $(\operatorname{tsupp}b)(x\operatorname{tsupp}h)^{-1}$. Thus we can exchange the two integrals. Apply `realQuotientCompactNormalization` on the quotient image of $C\operatorname{tsupp}h$. For $x\in ZC$ and $h(t)\ne0$, the orbit of $xt$ meets this enlarged compact set. The inner integral of $b(zxt)$ is then one. Integrating $h$ gives the result.

This argument concerns support and normalization. Smoothness requires an appropriate smoothing kernel and a separate regularity theorem.
