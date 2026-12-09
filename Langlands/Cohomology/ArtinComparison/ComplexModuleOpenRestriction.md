# Direct-image comparisons of open immersions over their images

Let `j : X ⟶ Y` be a morphism of schemes over `Spec ℂ` whose underlying morphism `j.left` is an
open immersion. The main result of this module concerns the direct-image comparison
`(j_* F)ᵃⁿ ⟶ jᵃⁿ_* (Fᵃⁿ)` of `complexModuleDirectImageComparison j` at a module `F` on `X`.
It is bijective on the sections over every open set of complex points of `Y` contained in the
complex points of the image of `j`. This is `complexModuleDirectImageComparison_app_sectionsBijectiveOn`.
Along the way the module shows that inverse images, direct images and analytification preserve
the property `SectionsBijectiveOn` of `SheafOfModulesSectionsBijective`.

## Preservation of sectionwise bijectivity

- `sheafOfModules_map_bijective_of_ge`: restriction of sections between two equal opens is
  bijective.
- `SectionsBijectiveOn.pullback`: let `p : X ⟶ Y` be a continuous map, `φ` a morphism from a
  sheaf of rings on `Y` to the direct image of one on `X`, and `ψ` a morphism of sheaves of
  modules on `Y` that is bijective on sections over the opens inside `U`. Then the inverse image
  of `ψ` along `φ` is bijective on sections over the opens inside the preimage of `U`.
  The restriction of `ψ` to the site of opens inside `U` is an isomorphism, by
  `sheafOfModules_isIso_iff_bijective`. By `pullbackOverOpensIso` (module `PullbackOverOpens`),
  restricting the inverse image to the opens inside the preimage of `U` is naturally isomorphic
  to restricting first and then taking the inverse image along the restricted ring map. So the
  restricted inverse image of `ψ` is an isomorphism, and its components are the components of
  the inverse image of `ψ` over the opens inside the preimage of `U`.
- `SectionsBijectiveOn.analytification`: analytification of modules is the inverse image along
  `complexPointToScheme`, and the preimage of a Zariski open `U` is `complexZariskiOpen X U`. So
  if `ψ` is bijective on sections over the opens inside `U`, its analytification is bijective on
  sections over the opens inside `U(ℂ)`.
- `SectionsBijectiveOn.schemePushforward` and `SectionsBijectiveOn.complexModulePushforward`:
  direct images along a morphism of schemes and along the map of complex points. The sections of
  a direct image over `W` are the sections over the preimage of `W`.

## The algebraic unit of an open immersion

`pullbackPushforwardAdjunction_unit_sectionsBijectiveOn` treats an open immersion of schemes
`f : X ⟶ Y` and a module `M` on `Y`. It states that the unit `M ⟶ f_* f^* M` is bijective on
sections over the opens inside the image of `f`.

Mathlib's restriction functor gives a second left adjoint of `f_*`
(`Scheme.Modules.restrictAdjunction`). The unit of this adjunction on sections over `W` is the
restriction of `M` from `W` to `f(f⁻¹ W)`. By `Adjunction.unit_leftAdjointUniq_hom_app`, the
unit of `f^* ⊣ f_*` is this unit followed by `f_*` applied to an isomorphism. When `W` lies in
the image of `f`, we have `f(f⁻¹ W) = W` (`Scheme.Hom.image_preimage_eq_opensRange_inf`), so the
restriction is bijective.

## The analytic unit of an open immersion

Let `j.left` be an open immersion. The map of complex points `jᵃⁿ = complexPointMap j` is then an
open embedding (`isOpenEmbedding_complexPointMap`, from `isOpenEmbedding_schemePointMap`).
`complexZariskiOpen_opensRange_subset` shows that the complex points of the image of `j.left`
lie in the image of `jᵃⁿ`. A complex point of `Y` landing in the image of `j.left` factors
through `j.left` by `IsOpenImmersion.lift`.

`complexPointPreimage` chooses the preimage under `jᵃⁿ` of a point in its image. Since `jᵃⁿ` is
injective, this is a two-sided inverse on the image.
`complexHolomorphicImageSections` transports a holomorphic function `g` on an open `V` of `X(ℂ)`
to the function `g ∘ (jᵃⁿ)⁻¹` on the open image `jᵃⁿ(V)`. This function is holomorphic.
Near a point `jᵃⁿ x`, write `g` as an ambient germ `g₀` at `x`. Then `g₀ ∘ (jᵃⁿ)⁻¹` is an
ambient function whose pullback along `jᵃⁿ` is `g₀`. It is holomorphic at `jᵃⁿ x` by
`IsComplexAnalyticAt.of_openImmersion_pullback`. It agrees with the transported function near
`jᵃⁿ x`, because `jᵃⁿ` maps neighbourhoods of `x` onto neighbourhoods of `jᵃⁿ x`
(`IsOpenEmbedding.map_nhds_eq`).

These maps form the ring map `complexHolomorphicImageRingMap`. It goes from the holomorphic
functions on `X(ℂ)` to the holomorphic functions on `Y(ℂ)` restricted along the image functor
of `jᵃⁿ`. Together with `complexHolomorphicRingMap j` it satisfies the two compatibilities of
Mathlib's `SheafOfModules.pushforwardPushforwardAdj` for the adjunction between images and
preimages of opens (`IsOpenMap.adjunction`). Both compatibilities hold pointwise because
`(jᵃⁿ)⁻¹` inverts `jᵃⁿ`. This gives `complexModuleRestrictionAdjunction`. Its left adjoint is
restriction of holomorphic modules to `X(ℂ)`, and its right adjoint is
`complexModulePushforward j`.

`complexModulePullbackPushforwardAdjunction_unit_sectionsBijectiveOn` then follows as in the
algebraic case. The unit of the restriction adjunction over an open `W` is the restriction from
`W` to `jᵃⁿ((jᵃⁿ)⁻¹ W)`. That open equals `W` when `W` lies in the complex points of the image
of `j`.

## The comparison of an open immersion

`complexModuleDirectImageComparison_eq_mateEquiv` (module `ComplexModuleDirectImageUnit`) writes
the comparison at `F` as the composite of three maps:

- the analytic unit at `(j_* F)ᵃⁿ`;
- `jᵃⁿ_*` applied to an invertible square of inverse images;
- `jᵃⁿ_*` applied to the analytification of the algebraic counit `j^* j_* F ⟶ F`.

The counit is invertible because the direct image along an open immersion is fully faithful
(Mathlib's instances for `Scheme.Modules.pushforward`). The first factor is bijective over the
opens inside the complex points of the image of `j`, and the other two are isomorphisms. This
proves `complexModuleDirectImageComparison_app_sectionsBijectiveOn`.
