# Pullback maps on smooth semilinear quasi-étale cohomology

This module constructs, for an equivariant arrow `f : X ⟶ Y` of
`SpaceOverField`, maps from the smooth cohomology of a smooth semilinear
quasi-étale `G`-sheaf on `Y` to the smooth cohomology of its pullback to `X`.
The cohomology is `SemilinearQuasiEtaleGlobalComparison.smoothCohomology`, the
right derived functors of smooth global sections on the twisted compact-probe
model. The pullback is `semilinearQuasiEtaleGSheafPullback` of
`VaryingFieldQuasiEtalePostcompose`.

## Setting

- `f : X ⟶ Y` is an arrow of `SpaceOverField.{u, v}` and
  `hf : QuasiEtaleTransfer f` is the hypothesis of
  `VaryingFieldQuasiEtalePostcompose`: postcomposition with `f` preserves and
  reflects `varyingFieldQuasiEtale` test arrows.
- `G : Type z` is a group, `ρX : G →* Aut X` and `ρY : G →* Aut Y`, and
  `hρ : ∀ g, (ρX g).asIso.hom ≫ f = f ≫ (ρY g).asIso.hom`.
- `R : Type (max (u + 1) (v + 1) z w)` is a commutative ring and `M` is
  `ModuleCat R`, as in `SemilinearQuasiEtaleGlobalComparison`.
- From the section on smooth sheaves on, `G` is a topological group. Both lift
  systems `semilinearCompactLiftSystem ρX` and `semilinearCompactLiftSystem ρY`
  have `HasFiniteEquivariantRefinements` for the twisted topologies. This is
  the instance hypothesis under which `smoothCohomology` is defined.

## Exactness of the sheaf pullback

`sheafPullback R hf ρX ρY hρ` is `twistedQuasiEtaleSheafPullback hf ρX ρY hρ M`,
with its source and target written as sheaves for
`twistedTopology ρ (varyingFieldQuasiEtaleTopology _)`, the form used by
`SemilinearQuasiEtaleGlobalComparison`. The two topologies are equal by
definition.

- `sheafPullback_additive`: the pullback is precomposition on presheaves, so it
  is additive.
- `sheafPullback_preservesFiniteLimits`: followed by the forgetful functor to
  presheaves, the pullback is precomposition with the opposite of
  `twistedQuasiEtalePostcompose`. That composite preserves finite limits, and
  the forgetful functor reflects them.
- `sheafPullback_preservesFiniteColimits`: by
  `twistedQuasiEtaleSheafPullbackRestrictionIso`, the pullback followed by
  restriction to the ordinary site over `X` is restriction to the ordinary site
  over `Y` followed by `sheafPushforwardContinuous` along
  `quasiEtalePostcompose hf`. Both restrictions are left adjoints by
  `TwistedOver.restrictionAdjunction`. Since `quasiEtalePostcompose hf` is
  continuous and cocontinuous, the pushforward is a left adjoint by Mathlib's
  `sheafAdjunctionCocontinuous`. So the composite preserves finite colimits.
  Restriction over `X` is faithful (`TwistedOver.restriction_faithful`). Its
  source is abelian and hence balanced, so it reflects isomorphisms. Since it
  also preserves colimits, it reflects finite colimits. The right Kan
  extensions these adjunctions need exist because the sites are essentially
  small and `ModuleCat` has the relevant limits.

## The base arrow and global sections

`basePullbackHom hf ρX ρY hρ` is the twisted arrow from the image of the base
object of `X` (the test object `X` with structure arrow `𝟙 X ≫ f`) to the base
object of `Y`. Its underlying arrow is `f` and its twist is trivial
(`basePullbackHom_left`, `basePullbackHom_twist`).
`twistedQuasiEtalePostcompose_map_baseEndo_comp` states that the image of
`baseEndo g` on `X`, followed by `basePullbackHom`, equals `basePullbackHom`
followed by `baseEndo g` on `Y`. Both arrows have twist `g`, and their
underlying arrows agree by `hρ g`.

`globalSectionsRepPullback R hf ρX ρY hρ` is the natural transformation from
`sheafGlobalSectionsRep` over `Y` to `sheafPullback` followed by
`sheafGlobalSectionsRep` over `X`. At a sheaf `F` it is restriction along
`basePullbackHom`, from `F` at the base of `Y` to `F` at the image of the base
of `X`, which is the global sections of the pullback
(`globalSectionsRepPullback_app_hom_apply`). In both representations `g` acts
by restriction along `baseEndo g⁻¹`. The commutation lemma for `g⁻¹` shows
that the map intertwines them. Naturality in `F` is naturality of a morphism
of sheaves at `basePullbackHom`.

`smoothGlobalSectionsPullback` applies `SmoothRep.smoothPartFunctor` to it. The
result is a natural transformation from the model's smooth global sections
`sheafGlobalSectionsSmooth` over `Y` to the pullback followed by the model's
smooth global sections over `X`. In the model, the smooth global sections of a
sheaf are the smooth vectors of its sections at the twisted base, with `G`
acting through the base endomorphisms.

## Smooth `G`-sheaves

`gSheafPullback R hf ρX ρY hρ` is `semilinearQuasiEtaleGSheafPullback hf ρX ρY hρ M`
between the categories of discrete sheaves for `twistedTopology`, the
categories on which `smoothCohomology` is defined. Its composite with the
inclusion of discrete sheaves over `X` is, by definition, the inclusion over
`Y` followed by `sheafPullback`.

- `gSheafPullback_additive` follows from that composite by
  `Functor.additive_of_comp_faithful`.
- `gSheafPullback_preservesFiniteLimits` and
  `gSheafPullback_preservesFiniteColimits`: the inclusions of discrete sheaves
  preserve finite limits and colimits (`LocalActionDiscretePart`), and so does
  `sheafPullback`. The fully faithful inclusion over `X` reflects them.

The Abelian structure and enough injectives on the discrete sheaves are
rebuilt privately exactly as in `SemilinearQuasiEtaleGlobalComparison`, from
`discreteSheaf_abelian` and `discreteSheaf_enoughInjectives` with the twisted
`HasSheafify` and enough injectives of module sheaves. The Abelian structure is
the same term, and the other arguments are propositions. So the derived functors
below are the ones in `smoothCohomology`.

`exactGlobalSectionsPullback R hf ρX ρY hρ` whiskers `smoothGlobalSectionsPullback`
with the inclusion of discrete sheaves over `Y`. It goes from
`exactGlobalSections` over `Y` to `gSheafPullback` followed by
`exactGlobalSections` over `X`.

## Pullback on cohomology

`smoothCohomologyPullback R hf ρX ρY hρ q` is a natural transformation

`smoothCohomology ρY R q ⟶ gSheafPullback R hf ρX ρY hρ ⋙ smoothCohomology ρX R q`.

It is the composite of two maps:

1. `NatTrans.rightDerived (exactGlobalSectionsPullback R hf ρX ρY hρ) q`, from
   the `q`-th right derived functor of smooth global sections over `Y` to that
   of `gSheafPullback` followed by smooth global sections over `X`. Both use
   injective resolutions of smooth `G`-sheaves over `Y`.
2. `ExactBaseChange.compComparisonNatTrans (gSheafPullback …) Γ_X q`, the
   comparison `Rᵠ(T ⋙ Γ_X) ⟶ T ⋙ Rᵠ Γ_X` for the exact functor `T`, from the
   Library's `ExactBaseChange`. Its components are the comparison maps of
   `AcyclicResolution.compComparison`. They are defined because the positive
   right derived functors of an exact functor vanish. `T` need not preserve
   injectives, and the module does not prove that this comparison is an
   isomorphism.

The module proves no functoriality of these maps in `f` and no compatibility
with composition of arrows.

## Relation to the sources

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, §1.2,
printed and PDF p. 3, attaches to a morphism `φ : X'(G') → X(G)` of spaces with
operators a morphism of quasi-étale sites and the inverse image `φ^*`. On the
compact-probe model, `VaryingFieldQuasiEtalePostcompose` realizes the inverse
image along an equivariant `f` with `G' = G` as restriction along
postcomposition. On pp. 4–5 of the same section, `Γ_{X(G)}` evaluates a sheaf
on the equivariant site at `X(G)`, and `Γ_{X{G}}` is the colimit, over open
subgroups `N`, of the evaluations at `X_{G/N}(G)`, with values in
discrete `G`-modules. Its right derived functors `H^q(X{G}, F)` are introduced
at the top of p. 5. In §1.6, printed p. 14, Berkovich writes `H^q(X'(G'), F)`
for the cohomology `H^q(X'(G'), φ^*F)` of the inverse image.

These constructions motivate the module but are not formalized by it. The
model's `sheafGlobalSectionsSmooth` evaluates a sheaf on the Library's twisted
compact-probe site at the twisted base and takes the smooth vectors for the
action of `G` through the base endomorphisms, and `smoothCohomology` is its
right derived functor on the model's smooth sheaves. The construction takes no
Hausdorffness of `X` or `Y` and no continuity of the actions on the spaces.
Reading the model's groups and maps as Berkovich's `H^q(X{G}, F)` and the maps
induced by `φ^*` requires an identification of the model's sheaves with the
source's equivariant sheaves, compatible with section functors and with
pullbacks. The section "The model and the groups of the source" of
`SemilinearQuasiEtaleGlobalComparison.Statement` describes the sheaf and
section comparison this identification would require. The maps of this module
go from the model's smooth cohomology of a sheaf to that of its pullback.

The construction here is the standard one for derived functors. Restriction
along `basePullbackHom` is a natural transformation `Γ_Y ⟶ T ⋙ Γ_X` of left exact
functors, where `T` is exact. Its right derived transformation, composed with
the comparison `Rᵠ(T ⋙ Γ_X) ⟶ T ⋙ Rᵠ Γ_X`, gives the map in each degree. The
module does not compare its maps with maps on Berkovich's sites.

## Sources

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
retained `Equish_1996` manuscript, §1.2, printed and PDF pp. 3–5, for the
inverse image, `Γ_{X(G)}`, `Γ_{X{G}}` and `H^q(X{G}, F)`, and §1.6, printed
p. 14, for the notation `H^q(X'(G'), F)`. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
