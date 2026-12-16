# Tame powers in the Iwahori radical

`kpAffineTamePower` proves `KPAffineTamePowerStatement`. Over a nonarchimedean
local field $F$, write $p$ for the residue characteristic and $I^+$ for
`AffineGeneric.iwahoriRadical` in $\mathrm{GL}_{m+1}(F)$. If $n$ is nonzero in
the residue field, then $g\mapsto g^n$ is a bijection of $I^+$ as a set.

`kpAffine_tendsto` proves $g^{p^j}\to1$ for $g\in I^+$. As in
`BaseChange.CyclicInductionIwahoriContraction`, the reduction of $g$ minus the
identity is strictly upper triangular, so its $(m+1)$-st power vanishes. Raising
$g$ to $p^{m+1}$ therefore gives identity reduction by the characteristic $p$
binomial formula. `tendsto_residueChar_powers_of_reduction_eq_one` in
`KPIntegralJordanDecomposition` gives convergence of the remaining tail.
`kpAffine_coprime` records the resulting `HasCoprimePowersTendingToOne` property.

For the bijection, adapt the Euler subsequence argument from
`KPIntegralJordanDecomposition`. Write $p^{\varphi(n)j}=1+n k_j$. Then
$((g^n)^{k_j})^{-1}$ converges to $g$. This determines $g$ uniquely from $g^n$.
Each term is itself the $n$-th power of $(g^{k_j})^{-1}\in I^+$. Since $I^+$
is compact and the group is Hausdorff, its image under the continuous power map
is closed and contains the limit. This proves surjectivity as well.
