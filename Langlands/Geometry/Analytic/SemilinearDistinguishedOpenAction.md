# Continuous semilinear operators on a distinguished open of a compact space

## Setting

`K` is a complete ultrametric field in universe `u`, and `A` is an
object of `K.CompatibleCategory.{u, v}`, a compatible affinoid atlas
presentation over `K`. Write `Q` for the localization functor on
compatible presentations and `S` for the saturation
`saturationFunctor.obj A`. The ambient object is
`X = withField K (Q.obj A)` in `SpaceOverField`, the category of
analytic spaces over varying fields; its underlying space is the space
of `A`, which is also the space of `S`.

`U` is a subset of the space of `A` with a proof `hU` that it is a
distinguished open of the localization of `S`.
`SaturatedAtlasPresentation.IsDistinguishedOpen`, defined in
`DistinguishedOpenRestriction`, is the conjunction of two conditions:
`U` is open, and the complement `Uᶜ` is an analytic domain of `S`
(`IsOriginalChartDomain` for the atlas of `S`). The space of `A` is
not assumed Hausdorff.

The first declaration uses only these data. The remaining declarations
assume in addition that the space of `A` is compact
(`[CompactSpace A.presentation.space]`), that `G` is a topological
group in an arbitrary universe `z`, and that `ρ : G →* Aut X` is a
homomorphism with `hρ : IsContinuousSemilinearAction ρ`.
`IsContinuousSemilinearAction`, defined in
`SemilinearAnalyticContinuity`, says that every function test
`V.IsNearIdentity (ρ g) s ε` with `ε > 0` on an affinoid probe `V` of
`X` holds for `g` in a neighbourhood of `1`.

## Declarations

`distinguishedOpenDomain A U hU` is the analytic domain
`S.openDomain U hU.1` of `S` with carrier `U`; it uses only the
openness of `U`.

`distinguishedOpenOperators A U hU ρ hρ` is an open subgroup of `G`. It
is `compactDomainOpenStabilizer` of `SemilinearCompactNeighborhoods`
applied to the analytic domain of `S` with carrier `Uᶜ` given by
`hU.2`; this carrier is compact because it is closed in the compact
space of `A`. By `mem_compactDomainOpenStabilizer`, an element `g`
belongs to it exactly when the image of `Uᶜ` under
`underlyingMap (ρ g).asIso.hom` equals `Uᶜ`. The module states no
separate membership lemma for `distinguishedOpenOperators`.

`distinguishedOpenAction A U hU ρ hρ` is a homomorphism from
`distinguishedOpenOperators A U hU ρ hρ` to
`Aut (withField K (Q.obj (semilinearDomainAtlas A (distinguishedOpenDomain A U hU))))`,
the automorphism group in `SpaceOverField` of the domain object of `U`
defined in `SemilinearCompactDomainAction`. It is
`semilinearDomainAction` for the restriction of `ρ` to the subgroup.
The invariance hypothesis of `semilinearDomainAction` is proved inside
the module: `underlyingMap (ρ g).asIso.hom` is a bijection of the
underlying space, so it carries `U = (Uᶜ)ᶜ` onto the complement of the
image of `Uᶜ`, which is `U` for `g` in the subgroup.

`distinguishedOpenAction_comm` proves, for every `g` in the subgroup,
that the automorphism `distinguishedOpenAction A U hU ρ hρ g` followed
by `semilinearDomainArrow A (distinguishedOpenDomain A U hU)` equals
that arrow followed by `ρ g`. It is `semilinearDomainAction_comm`.

`isContinuousSemilinearAction_distinguishedOpenAction` proves
`IsContinuousSemilinearAction (distinguishedOpenAction A U hU ρ hρ)`
for the subspace topology on the open subgroup. It applies
`isContinuousSemilinearAction_semilinearDomainAction` to the
restriction of `ρ` to the subgroup, which satisfies
`IsContinuousSemilinearAction` by `IsContinuousSemilinearAction.comp`
and the continuity of the subgroup inclusion.

## Scope

The subgroup is the full setwise stabilizer of the complement `Uᶜ`;
the module does not compare it with the setwise stabilizer of `U` as a
subgroup, and proves the invariance of `U` only for its elements. The
ambient space is the compact space carrying the given action: the
module does not extend an action from a base space to a compact space
quasi-étale over it, and does not treat a distinguished étale morphism
as a composite of such an extension with an open inclusion. It does
not compare the actions obtained from two presentations of the same
open subset, or the actions on two nested distinguished opens. It
states nothing about sections or sheaves on `U`.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.4, p. 7 (PDF p. 7), calls an open
subset of a compact analytic space distinguished when its complement
is an analytic domain. For a compact space `Ū` quasi-étale over a
space `X` with a continuous action of a group `G`, carrying the
extended continuous action of an open subgroup `G_Ū`, and a
distinguished open subset `U` of `Ū`, the passage states that the
action of `G` on `X` extends canonically to a continuous action of an
open subgroup on `U`, and gives as the reason that `Ū \ U` is a
compact analytic domain, so that `U` is invariant under an open
subgroup `G_U ⊂ G_Ū`. That manuscript assumes from §1.1, p. 1, onwards
that all analytic spaces are Hausdorff, and its notion of a continuous
action (§1.1, pp. 1–2) is stated with compact analytic domains and
bounds on analytic functions.

This module formalizes the last step of that passage, with the compact
space of `A` in the role of `Ū` and `G` in the role of `G_Ū`: the
extension of the action from `X` to `Ū` is not part of it. The passage
gives no argument for the continuity of the restricted action beyond
the invariance of `U`, and it does not discuss presentations by
atlases. The restricted action and its continuity are derived here
from the open stabilizer of a compact analytic domain and the
continuity of the action on an invariant analytic domain in the
Library. The Hausdorff hypothesis of the manuscript is not used; the
complement is compact as a closed subset of a compact space. The
manuscript is the literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
