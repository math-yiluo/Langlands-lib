# Fibres of the arithmetic specialization triangle

This module works on the henselian end trait `T` with origin `FourierEnd.zero`
over a field `k`, with structural map `b`, rational closed point `i` and generic
open immersion `j : η ⟶ T`. The strict trait is `Spec` of the strict
henselization `endStrictRing k`, mapping to `T` by `endStrictRingHom k`, and the
identity chart is the chart `𝟙 T` of `TraitSpecialization`. Coefficients are a
commutative condensed ring `Λ`, except in the last result.

## The strict special fibre lies over the closed point

- `strictTraitSpecialPoint_comp_endStrictRingHom`: the geometric special point
  of the strict trait, followed by the map to `T`, is the map from `Spec` of the
  strict residue field to the rational closed point `i`. Both sides are `Spec` of
  ring maps; the equation is `Spec.map` applied to
  `strictResidue_comp_endStrictRingHom` (the residue map of the strict ring
  restricts to the residue map of `endRing k` followed by the residue field
  extension), combined with `Spec.map_comp`.
- `traitNearbyModel_i_projection_comp`: for any chart `f : X ⟶ Spec (endRing k)`,
  the strict special fibre of `f`, mapped to `X` by the chart projection and then
  to the trait by `f`, factors through `i`. The proof composes the two pullback
  squares that define the strict chart and its special fibre with the previous
  equation.
- `traitStrictSpecial_projection`: the case `f = 𝟙 T`. The strict special fibre
  of the identity chart maps to `T` through `i`.
- `disjoint_range_puncturedEndToTrait_traitStrictSpecial`: the image of the
  strict special fibre of the identity chart in `T` is disjoint from the image of
  `j`. By the previous result it is contained in the image of `i`, and the
  images of `i` and `j` are complementary
  (`isCompl_endClosedPoint_puncturedEndToTrait` in `EndTraitBoundary`).

## Vanishing cycles of an extension by zero

- `isZero_strictSpecialPullback_openImmersionLowerShriek`: for a complex `C` on
  `η`, the derived pullback of `Dj_! C` to the strict special fibre of the
  identity chart is zero. The composite of the special-fibre inclusion and the
  chart projection has image disjoint from that of `j`, so the derived pullback
  of `Dj_! C` along it vanishes
  (`isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint`), and
  the derived pullback along a composite is the composite of derived pullbacks
  (`leftDerivedUpperStarComp`).
- `isIso_chartVanishingTriangle_mor₂_openImmersionLowerShriek`: for `Dj_! C`,
  the second arrow `Ψ ⟶ Φ` of the vanishing-cycles triangle of the identity
  chart is an isomorphism. The triangle is distinguished
  (`chosenCoconeTriangle_distinguished`) and its first vertex is the pullback to
  the strict special fibre, which is zero by the previous result, so
  `Triangle.isZero₁_iff_isIso₂` applies. Applied to
  `C = traitSpecializationGenericCone`, this is the last clause of
  `IsTraitSpecializationTriangle`.

## Constructibility of the generic cone

- `boundedConstructible_traitSpecializationGenericCone`: with coefficients
  `ℚ̄_ℓ` (`Profinite.padicAlgClRingObj ℓ`), for a bounded constructible complex
  `K` on `T` and an invertible restriction `Rb_* K ⟶ Li^* K`, the generic cone
  of specialization `Lj^* M` is bounded constructible, where `M` is the cone of
  the specialization arrow `Lb^* Li^* K ⟶ K`. Bounded constructible complexes on
  the noetherian scheme `T` form a triangulated subcategory
  (`isTriangulated_boundedConstructible_padicAlgClRingObj`) and are stable
  under derived pullback (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`).
  So `Lb^* Li^* K` is bounded constructible, hence so is the third vertex `M`
  of the distinguished cone triangle (`ext_of_isTriangulatedClosed₃`), and hence
  so is `Lj^* M`. This is the third clause of `IsTraitSpecializationTriangle`.

The specialization triangle `Lb^* Li^* K ⟶ K ⟶ Dj_! Lj^* M ⟶` plays the role
of the triangle `K' ⟶ K ⟶ j_! RΦ_η(K) ⟶` in the proof of
[Fu (2014), Lemma 4.1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf),
printed p. 113. The two results above about its third vertex are formal
consequences of the constructions and are not stated separately there: the
vanishing-cycles triangle of the identity chart has the strict special fibre as
its first vertex, and that fibre of an extension by zero from `η` vanishes.
`isIso_chartVanishingTriangle_mor₂_openImmersionLowerShriek` and the lemmas
before it are unconditional. `boundedConstructible_traitSpecializationGenericCone`
assumes that the restriction `Rb_* K ⟶ Li^* K` is invertible, since the generic
cone is defined through that hypothesis; the module does not prove it.
