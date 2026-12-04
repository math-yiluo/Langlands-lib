# Localization of the arithmetic specialization cone

This module works on the henselian end trait `T` with origin `FourierEnd.zero`
over a field `k`, with structural map `b`, rational closed point `i` and generic
open immersion `j : η ⟶ T`. Assume the restriction `Rb_* K ⟶ Li^* K` is
invertible. Let `M` be the chosen cone of the specialization arrow
`Lb^* Li^* K ⟶ K` (`traitSpecializationCone`).

- `isIso_closedPullback_traitSpecializationMap`: `Li^*` of the specialization
  arrow is invertible, because it equals the closed pullback identification
  `Li^* Lb^* Li^* K ≅ Li^* K` (`leftDerivedUpperStar_map_traitSpecializationMap`
  in `TraitSpecializationAdjunction`).
- `isZero_closedPullback_traitSpecializationCone`: `Li^* M` is zero. The functor
  `Li^*` is triangulated, so it sends the cone triangle to a distinguished
  triangle. Its first arrow is `Li^*` of the specialization arrow, which is
  invertible, so its third vertex vanishes (`Triangle.isZero₃_iff_isIso₁`).
- `traitSpecializationExtension_eq_counit`: the extension-by-zero map
  `Dj_! Lj^* M ⟶ M` of `TraitSpecialization` is the counit at `M` of the
  adjunction `Dj_! ⊣ Lj^*` with the total left derived pullback
  (`derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction'`). That
  adjunction is obtained from the levelwise adjunction `Dj_! ⊣ D(j^*)` by
  transport along `Lj^* ≅ D(j^*)`, so its counit is `Dj_!` of the comparison
  followed by the levelwise counit, which is the definition of the
  extension-by-zero map; the equation holds by `rfl`.
- `isIso_traitSpecializationExtension_of_isCompl`: for a closed immersion `i`
  and a quasi-compact open immersion `j` with complementary images, the
  extension-by-zero map is invertible. The open–closed triangle
  `Dj_! Lj^* M ⟶ M ⟶ Ri_* Li^* M ⟶` (`exists_distTriang_openClosed_derived`)
  has zero third vertex, so its first arrow is an isomorphism.
- `traitSpecializationTriangle_distinguished`: the triangle
  `Lb^* Li^* K ⟶ K ⟶ Dj_! Lj^* M ⟶` of `traitSpecializationTriangle` is
  distinguished, being isomorphic to the cone triangle by the identities and
  the extension-by-zero isomorphism.
- `isTraitSpecializationNatural`: a map `g : K ⟶ K'` extends to a map of
  specialization triangles whose first two components are `Lb^* Li^* g` and
  `g`. The first square commutes by `traitSpecializationMap_naturality`, and the
  third component is supplied by the completion axiom of triangulated
  categories. This proves the existence assertion `IsTraitSpecializationNatural`.
- `isIso_traitGenericFibreUnit`: the map `traitGenericFibreUnit` is invertible.
  It is the pullback to the geometric generic fibre of the unit
  `D ⟶ Lj^* Dj_! D`, followed by isomorphisms. That unit is invertible because
  the levelwise unit of `j_! ⊣ j^*` is (`Adjunction.isIso_mapDerivedCategoryAdjunction_unit`).

In the proof of
[Fu (2014), Lemma 4.1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf),
printed p. 113, `K''` is the mapping cone of `K' ⟶ K`, the canonical morphism
`j_! j^* K'' ⟶ K''` is a quasi-isomorphism `j_! RΦ_η(K) ⟶ K''`, and this gives
the distinguished triangle `K' ⟶ K ⟶ j_! RΦ_η(K) ⟶` in `D(S, Λ)`. The module
derives the corresponding statements in its own setting: the closed pullback of
the cone vanishes by the counit calculation of `TraitSpecializationAdjunction`,
and the open–closed triangle `exists_distTriang_openClosed_derived` then makes
the extension-by-zero map invertible. SGA 7 XIII (1.4.2)–(1.4.2.2), printed
pp. 97–98, constructs a different triangle, on the generic side: the
equivariant specialization map `sp^* K_s ⟶ K_η` is replaced by a degreewise split
injection `φ'`, and the third vertex is the equivariant cokernel `coker(φ')`, which
represents the cone of the specialization map (the cokernel of the original map
can differ from its cone).

`isIso_traitGenericFibreUnit` is unconditional. Every other result assumes that
the restriction `Rb_* K ⟶ Li^* K` is invertible, and
`isTraitSpecializationNatural` assumes this at both `K` and `K'`; the module does
not prove these hypotheses.
