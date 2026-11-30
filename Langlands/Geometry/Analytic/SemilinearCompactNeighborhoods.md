# Compact-domain stabilizers and semilinear point continuity

## Setting

`X` is an object of `SpaceOverField.{u, v}`, the category of analytic
spaces over varying complete ultrametric fields, and `G` is a group in
an arbitrary universe `z`. A homomorphism `ρ : G →* Aut X` is an action
of `G` on `X` by automorphisms of `SpaceOverField`. The arrow
`(ρ g).asIso.hom` has a field map, which need not be the identity, and
a map on points `underlyingMap (ρ g).asIso.hom`, a continuous self-map
of the underlying topological space `underlyingSpaceFunctor.obj X`,
which is the analytic point map followed by the projection from the
scalar extension. No Hausdorff or compactness assumption is made on `X`.

When `G` carries a topology, `IsContinuousSemilinearAction ρ`, defined
in `SemilinearAnalyticContinuity`, says that for every affinoid probe
`U` of `X`, every element `s` of the algebra of its greatest chart and
every `ε > 0`, the function test `U.IsNearIdentity (ρ g) s ε` holds for
all `g` in a neighbourhood of `1`. A passing test includes an
automorphism of the source of the probe that covers `ρ g`, so `ρ g`
then maps the point image of the probe onto itself
(`image_eq_of_isNearIdentity`).

The declarations on compact domains take a complete ultrametric field
`K`, an object `A` of `K.CompatibleCategory.{u, v}`, the ambient object
`withField K (Q.obj A)` with `Q` the localization functor, and the
saturation `S = saturationFunctor.obj A` of `A`. The underlying space
of the ambient object is the space of `A`, which is also the space of
`S`. An `S.AnalyticDomain` `D` is an analytic domain of the saturated
presentation, with underlying set `D.carrier`.

## Declarations

`pointAction ρ` is the `MulAction` of `G` on
`underlyingSpaceFunctor.obj X` with `g • x = underlyingMap (ρ g).asIso.hom x`.
It needs no topology on `G`. The two laws follow from `ρ` being a
homomorphism and the functoriality of `underlyingSpaceFunctor`. It is a
definition and not a global instance.

`eventually_preserves_compactDomain A ρ hρ D hD` takes a topology on
`G` (not assumed to be a group topology), a homomorphism
`ρ : G →* Aut (withField K (Q.obj A))`, a proof `hρ` of
`IsContinuousSemilinearAction ρ`, an analytic domain `D` of `S` and a
proof `hD` that `D.carrier` is compact. It proves that for all `g` in
a neighbourhood of `1`, the image of `D.carrier` under
`underlyingMap (ρ g).asIso.hom` is `D.carrier`. The proof covers
`D.carrier` by finitely many chart ranges of `S` contained in it
(`exists_finite_charts_of_isCompact`). For each such chart `i`, the
test of the function `0` with bound `1` on the probe
`saturatedChartProbe A i` holds near `1`, and the point image of that
probe is the range of the chart `i`
(`range_underlyingMap_saturatedChartProbe`), so `ρ g` preserves the
range of each of the finitely many charts for `g` near `1`, and hence
their union.

`compactDomainOpenStabilizer A ρ hρ D hD` assumes in addition that `G`
is a topological group. It is the `OpenSubgroup G` whose underlying
subgroup is the stabilizer of the set `D.carrier` for the action of `G`
on subsets induced by `pointAction ρ`. It is open because it contains
a neighbourhood of `1`, by `eventually_preserves_compactDomain`.

`mem_compactDomainOpenStabilizer` proves, by unfolding, that `g`
belongs to this subgroup if and only if the image of `D.carrier` under
`underlyingMap (ρ g).asIso.hom` is `D.carrier`.

`continuous_pointAction` takes an arbitrary object `X` of
`SpaceOverField`, a topological group `G`, a homomorphism
`σ : G →* Aut X` and a proof of `IsContinuousSemilinearAction σ`. It
proves that the map `G × underlyingSpaceFunctor.obj X →
underlyingSpaceFunctor.obj X` sending `(g, x)` to
`underlyingMap (σ g).asIso.hom x` is continuous for the product
topology. The proof writes `X` as `withField K (Q.obj A)` for a
compatible presentation `A`. For a point `x` and a neighbourhood `N` of
`x`, the saturated atlas has a finite set of charts through `x` with
ranges contained in `N` whose union `V` is a neighbourhood of `x`
(`HasAllLocalDomains.exists_finite_chart_nhds_subset`), and `V` is
preserved by `σ k` for `k` near `1` by the argument above. Given `g`
and a neighbourhood `W` of `g • x`, apply this to the preimage `N` of
`W` under the continuous map of `σ g`. For `k` near `g` and `y` in `V`,
the element `g⁻¹ k` is near `1`, so `(g⁻¹ k) • y` lies in `V`, and
`k • y = g • ((g⁻¹ k) • y)` lies in `W`.

## Scope

The module does not prove that the subgroups
`compactDomainOpenStabilizer` together with the function tests form a
basis of neighbourhoods of `1` in `G`; the topology of `G` is given and
only assumed to make the tests hold near `1`. It proves no converse
from joint continuity on points to `IsContinuousSemilinearAction`. The
stabilizer is that of a compact
analytic domain of the saturated presentation of the given atlas `A`;
the module does not transport it to a domain given in another
presentation of the same space. It proves nothing about the action on
sections over the domain.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.1, pp. 1–2, assumes that all analytic
spaces are Hausdorff and defines the topology of the automorphism
group `𝒢(X)` by the subgroups `𝒢_ε(X)` of automorphisms `σ` with
`σ(U_i) = U_i` and `ρ(σ_i^* f_ij − f_ij) ≤ t_ij` for a finite family
of compact analytic domains `U_i`, functions `f_ij` on them and
positive numbers `t_ij`; an action of a topological group `G` is
continuous if `G → 𝒢(X)` is continuous. The condition `σ(U_i) = U_i`
for one compact domain is the membership condition of
`compactDomainOpenStabilizer`. V. G. Berkovich, *Vanishing cycles for
formal schemes*, Invent. Math. 115 (1994), §6, printed pp. 557–558 (PDF
pp. 19–20), under the same Hausdorff hypothesis, gives the same
definition and remarks before Proposition 6.1 that every element of
`E(X)` is bounded below by an infimum of elements defined by triples of
an affinoid domain, a function on it and a positive number.

In the Library the continuity condition is stated with affinoid probes
only, so that the stabilization of an arbitrary compact analytic
domain is a theorem here and not part of the definition; the cited
passages state neither this deduction nor the joint continuity of the
action on points. Both are derived from the finite covering of a
compact analytic domain by charts of the saturated atlas and from the
neighbourhood bases of finite unions of charts in the Library. The
Hausdorff hypothesis of the sources is not used. The manuscript is the
literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
