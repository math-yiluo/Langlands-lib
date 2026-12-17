# Bounds for compactly supported and ordinary cohomology

`Langlands.Geometry.Perverse.cohomologyWeights` proves
[CohomologyWeightsStatement](CohomologyWeights.md). Fix an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$ and write $q=\#k$.

Write $a:X\to\operatorname{Spec}k$ for the structure morphism. At the
unique closed point of $\operatorname{Spec}k$, the residual degree is one
and the geometric point is an isomorphism onto the geometric fibre. Thus
the stalk bound for $\mathcal H^i(Ra_!K)$ bounds its global sections
with the same Frobenius. The direct image theorem for mixed complexes
and the stalk bound for mixed sheaves give the upper bound $w+i$ on
$H_c^i(\bar X,K)$.

The exchange isomorphism $D Ra_* K\simeq Ra_! D K$ and duality for
cohomology sheaves on the point identify $H_c^{-i}(\bar X,D K)$ with
$H^i(\bar X,K)^\vee$ as Frobenius modules. Suppose $K$ has weights at
least $w$, so $DK$ has weights at most $-w$. For every eigenvalue
$\alpha$ on ordinary cohomology,
`FrobeniusModule.hasEigenvalue_div_of_dual` applied to the evaluation
pairing gives $\alpha\ne 0$ and the eigenvalue $\alpha^{-1}$ on the dual.
The compact support bound in degree $-i$ therefore gives
$$
  |\iota(\alpha)|^{-1}\le q^{(-w-i)/2},
  \qquad |\iota(\alpha)|\ge q^{(w+i)/2}.
$$
For a proper structure map the comparison with compact supports gives
the opposite inequality for pure $K$.

If $w+i>0$, the bound excludes the eigenvalue $1$, so each fixed vector
is zero. A nonzero equivariant linear map would have a nonzero image,
giving an eigenvalue common to the source and target. Strict separation
of the bounds rules this out since $\#k>1$.
