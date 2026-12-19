# Reductive models of the simply connected derived cover and of a maximal torus in it

This module reduces `Langlands.GroupScheme.SimplyConnectedCoverModelStatement`
to the existence of simply connected central covers over the valuation ring of
a nonarchimedean local field. That existence is stated as
`Langlands.GroupScheme.LocalSimplyConnectedCentralCover`, and the module proves
the reduction. The target is the integral content of Waldspurger, Math. Ann. 343
(2009), §4.4, p. 144. There, the preimage of a hyperspecial subgroup in good
position with respect to a maximal torus is hyperspecial in the simply connected
cover, and in good position with respect to a maximal torus over the given one.
Only the base \(\operatorname{Spec}\mathcal O_F\) is used.

## Declarations

- `Langlands.GroupScheme.LocalSimplyConnectedCentralCover` (a `Prop`). Take
  a nonarchimedean local field `F` and a reductive group scheme `G` over
  \(\mathcal O_F\) with semisimple geometric fibres. Take a central isogeny
  `π : Sc ⟶ G_F` from a simply connected group `Sc` over `F`. Then there are a
  reductive `C` over \(\mathcal O_F\) with simply connected geometric fibres
  (`IsFibrewiseSimplyConnected`) and a central isogeny `p : C ⟶ G`. The
  generic cover `π` is part of the data so that the cover over
  \(\mathcal O_F\) can be built by descent from the generic fibre. Over an
  affine base in general this is Conrad, *Reductive group schemes*, 2014,
  Exercise 6.5.2(i). The module
  `Langlands.GroupScheme.IntegralModel.LocalSimplyConnectedCover` derives this
  proposition from the corresponding existence over strictly Henselian local
  rings.
- `Langlands.GroupScheme.simplyConnectedCoverModel_of_localSimplyConnectedCentralCover`:
  `LocalSimplyConnectedCentralCover.{u} → SimplyConnectedCoverModelStatement.{u}`.
- `Langlands.GroupScheme.simplyConnectedCoverModel_of_affineSimplyConnectedCentralCover`:
  `AffineSimplyConnectedCentralCoverStatement.{u} →
  SimplyConnectedCoverModelStatement.{u}`. The affine statement, applied to
  the base \(\operatorname{Spec}\mathcal O_F\), gives the local proposition,
  without using its generic cover.

## Mathematical content

Let `F` be a nonarchimedean local field with valuation ring
\(\mathcal O_F\). Let `𝒟` be a reductive model of `D`, and `t : T ⟶ D` a
maximal torus with a reductive model `𝒯` and a model morphism
`φT : 𝒯 ⟶ 𝒟` extending `t`. Let `d : Der ⟶ D` and `π : Sc ⟶ Der` be the
derived subgroup and a simply connected cover of it. Write \(\eta\) for
`Spec.algebraMap 𝒪[F] F`.

### The model of the cover

The first three conclusions follow the construction of
`reductiveModelSimplyConnectedCover_of_affineSimplyConnectedCentralCover`
(module `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction`).
The proof repeats its steps, with the local hypothesis in place of the affine
one:

1. `relativeDerivedGroup` gives a closed normal subgroup
   `j : 𝒟' ⟶ 𝒟.group`, with `𝒟'` reductive with semisimple geometric
   fibres, and a torus quotient of `𝒟.group` with kernel the range of `j`
   (Conrad, Theorem 5.3.1). Its generic fibre is the derived subgroup of `D`
   (`isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient`,
   `IsDerivedSubgroup.comp_iso_via_comap`). This gives `eD : Der ≅ 𝒟'_η`.
2. The hypothesis applies to `𝒟'` with the generic cover `π ≫ eD.hom`. It
   gives a reductive `𝒞` with simply connected geometric fibres and a central
   isogeny `p : 𝒞 ⟶ 𝒟'`. The
   generic fibre of `p` is a simply connected cover of `Der`
   (`fieldSimplyConnected_iff_geometricFiber`,
   `simplyConnectedCentralCoverUniversalProperty`). Uniqueness of simply
   connected covers (`IsSimplyConnectedCover.iso`) gives `eC : Sc ≅ 𝒞_η`
   compatible with `π`.
3. `𝒮` is the integral model with group `𝒞` and generic isomorphism
   `eC.symm`. Then `p ≫ j` is a model morphism `𝒮 ⟶ 𝒟` extending `π ≫ d`.
   It is finite, hence universally closed, so
   `IntegralModel.Hom.comap_integralPoints_of_universallyClosed` gives
   `𝒟.integralPoints.comap (rationalPoints.map (π ≫ d)) = 𝒮.integralPoints`.

### The maximal torus of the cover and its model

4. *The torus model is a closed fibrewise maximal torus.*
   `IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus` (module
   `Langlands.GroupScheme.IntegralModel.TorusModelFibrewiseMaximal`) shows
   that `φT.hom : 𝒯.group ⟶ 𝒟.group` is a closed subgroup that is a maximal
   torus on every residue fibre. `𝒯.group` is a relative torus
   (`relativeTorus_of_commutative_reductive`).
5. *Intersection with the derived group.* Let `𝒜` be the scheme-theoretic
   intersection of `φT.hom` and `j` (`commutativeSubgroupIntersection`), with
   inclusions `a : 𝒜 ⟶ 𝒯.group` and `iA : 𝒜 ⟶ 𝒟'`, so that
   `a ≫ φT.hom = iA ≫ j`. By `relativeTorus_relativeDerivedIntersection`,
   `isClosedSubgroup_commutativeSubgroupIntersectionSnd` and
   `isFibrewiseMaximalTorus_relativeDerivedIntersection`, `𝒜` is a relative
   torus and `iA` is a closed fibrewise maximal torus of `𝒟'`.
6. *Preimage in the cover.* `p` is an fppf quotient of `𝒞` by its central,
   flat, closed kernel. The fourth clause of `relativeCentralQuotient`
   (statement `RelativeCentralQuotientStatement`; Conrad, Corollary 3.3.5 and
   Exercise 5.5.9(i)) gives a relative torus `𝒯''` and a closed fibrewise maximal
   torus `i' : 𝒯'' ⟶ 𝒞` whose range is the preimage under `p` of the range of
   `iA`. In particular the range of `i' ≫ p` lies in the range of `iA`. The
   factorisation through a represented subgroup
   (`SubgroupFunctor.IsRepresentedBy.factorHom`) gives `g' : 𝒯'' ⟶ 𝒜` with
   `g' ≫ iA = i' ≫ p`.
7. *Generic fibres.* `T'` is the generic fibre of `𝒯''`, and `𝒯'` is the
   integral model with group `𝒯''` and the identity generic isomorphism.
   It is reductive because relative tori are reductive
   (`RelativeTorus.IsTorus.isReductive`). The torus `t' : T' ⟶ Sc` is the
   generic fibre of `i'` followed by `𝒮.genericIso`
   (`IntegralModel.genericTorusMap`). It is maximal because `i'` is maximal on
   every fibre (`IntegralModel.isMaximalTorus_genericTorusMap`), and `i'` is a
   model morphism `𝒯' ⟶ 𝒮` extending `t'`. The homomorphism `g : T' ⟶ T` is
   the generic fibre of `g' ≫ a` followed by `𝒯.genericIso`. The identity
   `t' ≫ π ≫ d = g ≫ t` holds because `i' ≫ p ≫ j = (g' ≫ a) ≫ φT.hom` over
   \(\mathcal O_F\). It then follows from the compatibilities of `p ≫ j` and
   `φT` with the generic isomorphisms.
