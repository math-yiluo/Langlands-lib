# Negative extraction and the tempered block count

`hntNegative` proves [HNTNegativeStatement](HNTNegative.md) by constructing
an [HNTChains.Link](HNTChains.md). For a tempered label $\sigma$, set
$z=A^{-1}(X.\mathrm{code}(\sigma))$. Relate $a$ to $\sigma$ exactly when
`H.rel a z` holds.

Fix an allowed $d\ge 2$ and a coordinate $y$ with $2(x+y)+d=1$. Write $m$
for the multiplicity of $(b,d)$ in the parameter of $\sigma$ and $P_j$ for
`X.power b d σ j`, the undivided positive power on the basis vector of
$X.\mathrm{code}(\sigma)$. Suppose the highest GL derivative has order $k$
and leaves data $a'$. The extraction hypothesis `H.extract` supplies a
constituent $z'$ related to $a'$ with nonzero coefficient in $N_d^k[z]$.
By `AubertDerivative.power` and `aubertAction_apply`, this coefficient is
$P_k(Az')$. The assumed vanishing of $N_d^{k+1}[z]$ gives $P_{k+1}=0$ by
`AubertDerivative.power_zero_iff`.

The helper `order_le_of_next_zero` shows that $D^i v\ne 0$ and
$D^{j+1}v=0$ imply $i\le j$. Indeed, if $i=j+1+\ell$, then
$D^i v=D^\ell(D^{j+1}v)=0$. Applying this to $P_k\ne 0$ and the tempered
bound $P_{m+1}=0$ gives $k\le m$, even when the block is absent.

When the block is present, the assumed [top packet realization](JacquetSpectrum.md)
gives `Top.none_iff`, so the full derivative succeeds exactly when $P_m\ne 0$.
In that case $P_{k+1}=0$ gives $m\le k$ by the same helper. Conversely, if
$k=m$, then the coefficient at $Az'$ already proves $P_m\ne 0$.

If the derivative returns $\sigma'$, `single_eq_some_iff` identifies $P_m$
with $m!$ copies of the single label $X.\mathrm{code}(\sigma')$. Since
$k=m$, its coefficient at $Az'$ is nonzero, forcing
$X.\mathrm{code}(\sigma')=Az'$. Taking the inverse image under $A$ gives
exactly the required relation between $a'$ and $\sigma'$.
