# The oriented coroot condition on the compact Weyl sum

For a compact Cartan let $H_\beta$ denote `compactCartanCorootGenerator`, normalized by $\beta(H_\beta)=2i$ for a root $\beta$. The function `corootOrientation` at $Y$ is the indicator of $Y=-H_\beta$ minus that of $Y=H_\beta$. The inverse action `discreteSeriesWeylInverse` uses the same normalizer representative as `discreteSeriesWeylRate`.

For the positive systems $S\cup\{\beta\}$ and $S\cup\{-\beta\}$ and compact normal $N$ of an inverse Cayley Cartan, `compactWallJumpSum_eq_oriented` rewrites the compact Weyl sum for a group of inner type as

$$
 \sum_j \det(j)\left([j^{-1}N=-H_\beta]-[j^{-1}N=H_\beta]\right)\exp((j\lambda)(y)).
$$

Thus the dependence on the two chambers reduces to the oriented coroot condition. The sign order comes from using the negative normal rate as selector in the positive split chamber.

The proof uses the split Weyl index associated to $j$. By `IsWallWeylAction.normal` and compact coroot transport, all imaginary linear forms have the same value at $j^{-1}N$ and at some compact coroot generator $H_\gamma$. The imaginary multiples of real linear forms separate vectors, proving `exists_compactCoroot_normal`. Strict dominance of twice the half sum in each chamber gives the two opposite signs at $H_\beta$, and negation gives the reversed signs at $-H_\beta$. At any other coroot generator one of $\gamma,-\gamma$ lies in $S$, so both tests agree. Applying `wallJump_eq_corootOrientation` term by term proves the formula.
