# Real strips and growth of Weyl orbit sums

Arthur, *A stable trace formula III*, §4, pp. 44–46, uses a strip bounding real parts of archimedean parameters on the support of discrete distributions. This module gives an alternative analytic criterion for the strip used in Lemma 4.1. The criterion concerns a set $S$ of labels in `Representatives` of `LaplaceSelection`.

For each vector $v$ and natural number $n$, `orbitSum` is the Laplace transform at $z_\omega$ of the sum of point masses at $nwv$ over the finite group $W$. The sum counts multiplicities. `OrbitGrowth` requires, for each $v$, a rate $R_v>0$ such that every $\omega\in S$ admits a constant $C_{\omega,v}$ with
$$
\left|\sum_{w\in W}\exp(z_\omega(wv))^n\right|
 \le C_{\omega,v}R_v^n \qquad (n\ge 0).
$$

## Detecting individual bases

`norm_le_of_pow_sum` shows that a bound $C R^n$ for a finite sum of powers forces every base to have modulus at most $R$. Otherwise divide all the bases by one of modulus larger than $R$. The normalized power sum tends to zero and at least one normalized base equals one.

Write $b_j$ for the new bases. For each index with $b_j\ne 1$, apply the forward shift minus $b_j$ times the identity to the sequence. Each operation preserves convergence to zero, and it multiplies the summand with base $b_i$ by $b_i-b_j$. The resulting sequence is constant, equal to the positive multiplicity of one times the nonzero product of the factors $1-b_j$. This contradiction also covers coincident bases.

## The strip

For the identity element of $W$, the bound on the base gives $\Re z_\omega(v)\le\log R_v$. Applying it also at $-v$ bounds absolute values pointwise. On a complete real parameter space the uniform boundedness principle yields a common bound on the operator norms of the real parts. Conversely a bound $r$ gives rate $\exp(r\|v\|)$ by the triangle inequality and the isometric group action. `orbitGrowth_iff` records this equivalence. Establishing the growth estimate for any given set of discrete characters is a separate step.
