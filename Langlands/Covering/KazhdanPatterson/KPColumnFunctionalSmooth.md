# Smoothness of the standard column functional on the smaller mirabolic

`Langlands.KazhdanPatterson.MirabolicRank.KPColumnFunctionalSmoothStatement` uses a representation $\rho$ of a covered mirabolic group of matrix size $m+2$ over a nonarchimedean local field, a smooth dual vector $\ell$, product additive Haar measure on $F^{m+1}$, and the standard last-coordinate character $\chi$ from `KPColumnFunctionalNonzero`. Suppose a linear form $L$ satisfies the difference formula

$$
\int \chi(-c)\ell\big(\rho(u(c))(\rho(u(d))v-v)\big)\,dc=(\chi(d)-1)L(v)
$$

for every column $d$ and vector $v$. Then $L$ is fixed on a neighborhood of the identity in the preimage of the embedded smaller mirabolic group.

## Proof

The linear part $A_g$ of each element of this preimage fixes the last row of the identity under right multiplication. Thus $\chi(A_g d)=\chi(d)$. Near the identity, $g$ fixes $\ell$ and $\det A_g$ is a unit by local constancy of the valuation away from zero. The change of variables $c\mapsto A_g c$ preserves product Haar measure there by `integral_mulVec`. The lemma `columnIntegral_translate` combines this fact with conjugation of the lifted column.

Choose $d$ with $\chi(d)\ne1$. In `kpColumnFunctionalSmooth` the difference formula at $A_g d$ and $\rho(g)v$ has the same integral as at $d$ and $v$ by this change of variables. Cancelling $\chi(d)-1$ gives $L(\rho(g)v)=L(v)$ throughout the chosen neighborhood.
