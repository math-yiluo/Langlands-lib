# The continuous semilinear action on a compact analytic domain

## Setting

`K` is a complete ultrametric field in universe `u`, and `A` is an
object of `K.CompatibleCategory.{u, v}`, a compatible affinoid atlas
presentation over `K`. No Hausdorff or compactness assumption is made
on the space of `A`. Write `Q` for the localization functor on
compatible presentations, `R` for the localized saturation functor,
which is fully faithful, and `S` for the saturation
`saturationFunctor.obj A`. The ambient object is
`X = withField K (Q.obj A)` in `SpaceOverField`; its underlying space
is the space of `A`, which is also the space of `S`. Throughout, `D` is
an `S.AnalyticDomain`, an analytic domain of the saturated
presentation with underlying set `D.carrier`; it is not assumed compact
unless this is stated.

`G` is a group in an arbitrary universe `z` and `ρ : G →* Aut X` is a
homomorphism. `IsContinuousSemilinearAction`, defined in
`SemilinearAnalyticContinuity` for a group with a topology, says that
every function test `U.IsNearIdentity (ρ g) s ε` with `ε > 0` on an
affinoid probe `U` holds for `g` in a neighbourhood of `1`.

## The domain object

`semilinearDomainAtlas A D` is the compatible presentation underlying
the saturated presentation `S.domain D` of the domain: its space is
`D.carrier` with the subspace topology.

`semilinearDomainInclusion A D` is a map
`Q.obj (semilinearDomainAtlas A D) ⟶ Q.obj A` of localized compatible
presentations. It is the preimage under `R` of the localization of the
morphism of saturated presentations obtained by composing the
saturation comparison isomorphism (`saturationIso`) of `S.domain D`
with the inclusion `S.domainInclusion D`.
`map_semilinearDomainInclusion` is this defining equation.

`semilinearDomainInclusion_isAnalyticDomainEmbedding` proves that
`R.map (semilinearDomainInclusion A D)` is an analytic-domain embedding
in the sense of `IsAnalyticDomainEmbedding`. The composite of the
comparison isomorphism and the domain inclusion is a domain embedding
of saturated presentations, and
`isAnalyticDomainEmbedding_localizationFunctor_map_of_isDomainEmbedding`
of `StrongDomainImageRecognition` applies.

`semilinearDomainArrow A D` is the inclusion as an arrow of
`SpaceOverField` with identity field map, from
`withField K (Q.obj (semilinearDomainAtlas A D))` to `X`.
`range_semilinearDomainArrow` proves that the range of its map on
points is `D.carrier`.

## Actions on the domain

`semilinearDomainAction A D ρ hInv` takes a hypothesis `hInv` that for
every `g` the image of `D.carrier` under `underlyingMap (ρ g).asIso.hom`
equals `D.carrier`. It is the homomorphism
`G →* Aut (withField K (Q.obj (semilinearDomainAtlas A D)))` given by
`invariantAnalyticDomainAction` of
`SemilinearAnalyticDomainRestriction` for the inclusion above. No
topology on `G` is used, and `D` need not be compact.
`semilinearDomainAction_comm` proves, for every `g`, that the
restricted automorphism followed by `semilinearDomainArrow A D` is
`semilinearDomainArrow A D` followed by `ρ g`.

`isContinuousSemilinearAction_semilinearDomainAction` assumes a
topology on `G`, not necessarily a group topology, and
`IsContinuousSemilinearAction ρ`. It proves
`IsContinuousSemilinearAction (semilinearDomainAction A D ρ hInv)`.
The proof has three steps. A probe `U` of the domain object, composed
with the domain inclusion, is a probe `V` of `X` with the same
presentation and the same greatest chart: the inclusion of `U` is an
isomorphism followed by the inclusion of a chart domain of the
saturation of the domain presentation, the composite of that inclusion
with the domain embedding above is a domain embedding whose source has
a chart containing all others, and
`isAffinoidDomainEmbedding_map_of_greatestChart` gives the affinoid
domain condition. A passing test of `ρ g` on `V` gives an automorphism
`a` of the common source of `U` and `V` that covers `ρ g` through the
arrow of `V`, together with a bound on the Banach spectrum of the
algebra of the greatest chart for the bounded pullback of `a`
(`boundedPullback_of_isNearIdentity`). Cancelling the monomorphism
`semilinearDomainArrow A D` shows that `a` covers the restricted
automorphism through the arrow of `U`, and
`isNearIdentity_of_boundedPullback` returns the test on `U`.

`IsContinuousSemilinearAction.comp` takes an arbitrary object `X` of
`SpaceOverField`, groups `G` and `H` with topologies, a homomorphism
`σ : G →* Aut X` with `IsContinuousSemilinearAction σ` and a continuous
homomorphism `ν : H →ₜ* G`. It proves
`IsContinuousSemilinearAction (σ.comp ν.toMonoidHom)`: the set of `g`
passing a test is a neighbourhood of `1 = ν 1`, and its preimage under
`ν` is a neighbourhood of `1`.

## The compact case

The remaining declarations assume that `G` is a topological group,
that `IsContinuousSemilinearAction ρ` holds (`hρ`) and that `D.carrier`
is compact (`hD`). The open subgroup
`compactDomainOpenStabilizer A ρ hρ D hD` of
`SemilinearCompactNeighborhoods` consists of the `g` with
`underlyingMap (ρ g).asIso.hom '' D.carrier = D.carrier`.

`compactDomainAction A D ρ hρ hD` is the homomorphism from that open
subgroup to `Aut (withField K (Q.obj (semilinearDomainAtlas A D)))`
given by `semilinearDomainAction` for the restriction of `ρ` to the
subgroup. `compactDomainAction_comm` is its commuting square with
`semilinearDomainArrow A D` and `ρ g`.

`isContinuousSemilinearAction_compactDomainAction` proves
`IsContinuousSemilinearAction (compactDomainAction A D ρ hρ hD)` for
the subspace topology on the open subgroup. It combines the two
preceding theorems with the continuity of the subgroup inclusion.

## Scope

The module does not compare the actions on two nested domains. The
domain
is an analytic domain of the saturation of the given presentation `A`;
the module does not transport the action to a domain presented by
another atlas. It states nothing about sections over the domain or
about sheaves. Compactness of `D.carrier` is used only to obtain the
open stabilizer.

## Source

The analytic space structure on an analytic domain and its universal
property are those of V. G. Berkovich, *Étale cohomology for
non-Archimedean analytic spaces*, Publ. Math. IHÉS 78 (1993), §1.3,
Definition 1.3.1 and the paragraph after it, printed p. 23 (PDF p. 20):
the affinoid domains contained in an analytic domain `Y ⊂ X` define an
affinoid atlas on `Y`, with a canonical morphism `ν : Y → X` through
which every morphism with image in `Y` factors uniquely. Morphisms
between analytic spaces over varying fields are in §1.4, printed p. 30
(PDF p. 27). V. G. Berkovich, *Étale equivariant sheaves on p-adic
analytic spaces* (unfinished manuscript, 1996), §1.1, pp. 1–2, assumes
all analytic spaces Hausdorff and defines a continuous action of a
topological group through the subgroups of automorphisms `σ` with
`σ(U_i) = U_i` and bounds `ρ(σ_i^* f_ij − f_ij) ≤ t_ij` for compact
analytic domains `U_i`.

The cited passages do not state that the stabilizer of a compact
analytic domain acts continuously on that domain, and they do not
discuss presentations by atlases. The restricted action and its
continuity are derived from the universal property of analytic
domains, the recognition of affinoid domain embeddings with a greatest
chart and the comparison of the function test with the bounded
pullback on the greatest chart in the Library. The Hausdorff
hypothesis of the manuscript is not used. The manuscript is the
literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
