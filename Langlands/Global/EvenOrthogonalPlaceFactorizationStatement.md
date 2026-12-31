# Integral factorization for even special orthogonal groups

`EvenOrthogonalPlaceFactorizationStatement`, in the namespace
`Langlands.Global.EvenOrthogonalGroupScheme`, states the integral form
of Arthur, *The endoscopic classification of representations*, §2.3,
p. 85, (2.3.13)–(2.3.14), using the local operator of p. 82, (2.3.7).
It concerns the region where the global operator is given by its
integral. The module states no meromorphic identity and gives no proof.

## Hypotheses

Let `G = evenSO K m d` over a number field and take chambers `e,e'`
of the same cuts, with parabolics `P,P'` and common Levi `M`. Supply
the parabolic root presentation `r` of `(P,M)`, the split torus and
Weyl group instances needed to test regularity, connected reductivity,
parabolicity of `P`, the rational Levi and product decomposition of
`P` and the geometric unipotent radical conditions for both chambers.

Take a maximal compact `𝒦` of the adelic group with Iwasawa
decompositions `hK,hK'` for the two parabolics. The function `φ` is
automorphic on the parabolic quotient for `P` with the given closed
matrix realization, smooth structure, differential data and compact
at infinity. These are the source hypotheses of the inverse statement
in `EvenOrthogonalIntertwiningInverseStatement`.

At a finite place `u` take `U : FinitePlaceData d u` and take a family
`D` of local data to normalize the other finite places. The measures
`mu_inf, mu_fin` on the quotients at infinity and at finite places away
from `u` are arbitrary subject to `IsPinnedAwayMeasure` for `D` and
`IsFubiniCompatible` for `U`. The separate existence statement uses
components of a global character away from `u`.

## Conclusion

For some real `R`, for every `λ` with `r.IsRegularParameter hA hT R λ`
and every `x ∈ G(𝔸_K)`, the value of `sameLeviIntertwiningOperator` is

```
m_P'(x)^(-λ') ∫_{n_u} ∫_{n_∞} ∫_{n_f} φ_λ(n_f n_∞ ι_u(n_u) x).
```

Here `φ_λ = hK.parameterTwist φ λ`, `λ'` is the transport by
`weylParameter` through the common Levi, and `m_P'(x)^(-λ')` is
`hK'.heightPower (-λ') x`. The innermost integral uses `mu_fin`,
the middle one `mu_inf` and the outer one `localChamberMeasure U he he'`
with the embedding `finitePlaceEmbedding (m := m) U`.

The order of multiplication is the order from iterating
`AdelicGroupPoints.weylQuotientIntegral`. The three subgroups have
disjoint supports and commute with each other. The integrand therefore
agrees with the order in the measure condition. Absolute convergence
for sufficiently regular real part and the left invariance of the
twisted section allow the measure decomposition to be applied.
The formula groups the places into three parts. It does not further
factor the archimedean operator or choose a local induced section.
When such a section and a smooth dual test give the slice of the two
inner integrals, `AdelicGroupPoints.weylQuotientIntegral_slice`
relates the last integral to a local operator realizing (2.3.7).
