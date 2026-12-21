# Regrouping the modified weight by intermediate Levis

`ChamberWeight.leviWeight` proves [LeviWeightStatement](LeviWeight.md) by
combining [normalSpan](LeviNormalSpan.md) with `signedLevi`. The latter
regroups the finite sum in [signedSegments](RootWeightProof.md) at the
parameters
\[
  t_i=c_i\log |\chi_i(b)-\chi_i(b)^{-1}|_F.
\]
The absolute value uses the residue normalization. Both `parameters` and
`LogGerm.monomial` use `Real.log`, including its value at zero. This is a
pointwise calculation for the given heights and characters.

## Which selections contribute

Write $Z=\operatorname{centralSpace}(R)$, $V_L=L\cap Z^\perp$ and
$U_L=a\cap L^\perp$. Put $x_i=\operatorname{pr}_a\alpha_i$ and
$W_s=\operatorname{span}\{x_i:i\in s\}$. Since $Z\subseteq a$ and
$\alpha_i$ vanishes on $Z$, $x_i$ already lies in $V_a$. Thus
`project_direction` removes the extra projection in the Gram factor of
`piece`. By `gramVolume_ne_zero_iff`, a dependent selection contributes zero.

In `regroup`, forget the Levi in a pair $(L,s)$ where $s$ belongs to
`BasisRestriction.Index` for $U_L$ in degree $\dim U_L$. Independence
gives $\dim W_s=\#s$. Containment and equality of dimensions now give
$W_s=U_L$ (`span_of_index`). The uniqueness in `normalSpan` therefore
makes the forgetful map injective. Conversely, every independent $s$ is a
basis of $W_s$, and `normalSpan` provides $L$ with $W_s=U_L$. Hence the
map misses only zero terms. `Fintype.sum_of_injective` and
`Fintype.sum_sigma` turn the sum into one over Levis and then their bases,
counting subsets of indices once even when the original list repeats roots.

## The two factors for a fixed Levi

For each of these bases the last factor of `piece` is the volume of the
hull of the points $-H_P$ projected to
\[
  V_a\cap W_s^\perp=V_a\cap U_L^\perp=V_L
\]
by `relativeSpace_inf_normal_orthogonal`. Under the positivity hypotheses
on $-H$ and $-G_L$ and the compatibility `HeightsUnder`, this volume equals
`twistedWeight R L (G L)` after coercion to the complex numbers. This step
uses [twistedWeight_eq_projectedWeight_of_heightsUnder](CentralizerWeight.md)
with [weightHull](WeightHullProof.md).

For the other factor, `signed_gram` applies `gramVolume_transform` to the
diagonal matrix of the $c_i$. Its absolute determinant contributes
$\prod_{i\in s}|c_i|$. Each $x_i$ in the basis is nonzero, so
\[
 |c_i|\operatorname{sign}\langle x_i,c_i x_i\rangle=c_i
\]
for negative, zero and positive $c_i$. In `basis_value`, the equivalence
used by `enumerate` preserves Gram volume by `gramVolume_reindex` and
preserves products by `Equiv.prod_comp`. Multiplying by the logarithmic
monomial of the permitted character tuple therefore gives exactly
\[
 \operatorname{GramVol}((x_i)_{i\in s})\prod_{i\in s} t_i.
\]
Summing this expression over the bases of $U_L$ gives the value of
`basisSum` at $b$. The empty selection corresponds to $L=a$ and contributes
coefficient one by the empty determinant and product conventions. Factoring
out the common weight for each $L$ yields the claimed identity.
