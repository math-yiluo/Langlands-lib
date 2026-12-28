# Ordered orbital comparison on a mixed Levi

`Langlands.Endoscopy.Tempered.MixedOrbitalStatement` is an internal reduction
for [AGIKMS](https://arxiv.org/abs/2410.13504v3), Appendix D.2, pp. 181–182.
It uses the extension convention in §1.10, pp. 29–30, and the product-test
argument in Lemma 6.3.1, pp. 106–107. The construction combines
[OrderedResidual](../CoTempered/OrderedResidual.md) and the index conversion in
[LeviIndex](../CoTempered/LeviIndex.md) with the full GL product in
[MixedLeviActionStatement](MixedLeviActionStatement.md). It does not require
an extension at each GL slot.

## Two representatives

Write $y$ for the residual parameter, $c$ for a support class, $\pi_c$ for
the inducing representation and $\rho_c$ for its residual factor. The given
extension $T_c$ implements $(\theta,\operatorname{Int}(\varepsilon))$.
`MixedLevi.original` is $\pi_c(1,\varepsilon^{-1})T_c$.
`MixedLevi.pointTrace` sums the twisted traces for these original operators
with the Arthur weights over all packet occurrences and divides by the index
of the identity subgroup on residual points. `MixedLevi.trace` instead uses
$T_c$ with the inverse left translation on the residual test and the table
index. The GL measure in both cases is the product Haar measure.

## Matching hypotheses

Assume the ordered image and lifting statements, ordered residual geometry,
ECR2 at the indicated strictly smaller tempered keys, a tempered residual
row with zero Arthur element and equal pairings at equal labels. Require
`ResidualComponent` away from split $O(0)$ and `TrivialEndpoint` for the table.
Only the GL automorphism must have a positive period.

Let $\Phi$ be the twisted distribution of the chosen GL extension $U$.
Use GL orbital distributions $O_\gamma,E_\gamma$ and a GL target
distribution $S$. On a set $F$ spanning the GL test space, require a
transfer $g$ of each $f$ satisfying
$O_\gamma(f)=E_\gamma(g)$ for all $\gamma$ and $\Phi(f)=S(g)$.
These GL comparisons are hypotheses. No nonvanishing test is specified.

For a full Levi test $\varphi$ and target $k$ supported on the two residual
identity components, assume the defining trace identity at point indices
whenever, for every $\gamma,\delta$,

$$
 r\,(O_\gamma\otimes Y^{\rm src}_\delta)(\varphi)
   =(E_\gamma\otimes Y^{\rm tgt}_\delta)(k).
$$

Here $Y$ is the ordered cut. Lean evaluates the residual distribution first.
The scalar $r$ is `LeviIndex.ratio`, the correction for the residual source
divided by the product of the two corrections for its targets. Each correction
is two at split $O(0)$ and one elsewhere. The identity equates
`MixedLevi.pointTrace` to `LeviIndex.pointTarget` for $S$. This is an
explicit normalization input in point-index coordinates. Applying it to
an unweighted convention requires translating the orbital and packet
normalizations together.

## Consequences

The conclusion gives `Generic.ProductECR`, determinant compatibility,
naturality on the residual restrictions, a detecting GL test in $F$ with
the supported residual comparisons, and the unrestricted product trace.
At each occurrence $j$ with class $c_j$ the two operators are

$$
 T_{c_j}=\langle s,j\rangle\,(U\otimes\rho_{c_j}(\varepsilon)),\qquad
 \pi_{c_j}(1,\varepsilon^{-1})T_{c_j}=\langle s,j\rangle\,(U\otimes 1).
$$

At split $O(0)$ the point group is trivial, so there is no exterior element.
The conclusion there also gives `SignedResidualGeneric` for every residual
subgroup and character. This concerns the signs on generic members and does
not assert existence of a generic member.
