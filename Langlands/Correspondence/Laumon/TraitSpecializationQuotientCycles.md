# Vanishing cycles of the quotient map of the arithmetic specialization triangle

Module `Langlands.Correspondence.Laumon.TraitSpecializationQuotientCycles`. Everything in the
module is proved; the main theorem has an explicit hypothesis on specialization, described below.

## Functorial cones

`Langlands.CategoryTheory.FunctorialCone.isIso_transportMap_iff`: for a functorial cone `H` and a
family of distinguished triangles `hd` on the same morphisms, the transported map
`H.transportMap hd g` is an isomorphism exactly when `H.functor.map g` is. The transported map is
`H.functor.map g` conjugated by the comparison isomorphisms of third vertices.

## The cone of specialization on a strict chart

Let `f : X ⟶ Spec A` be a strict chart over `ι : A ⟶ endStrictRing k`, and assume
`StrictTraitGenericPointsWeaklyEtaleStatement` (hypothesis `hW`). The triangles
`chartConeTriangle Λ f` are the derived cone triangles of the natural transformation obtained by
applying `i^*` to the unit of the underived adjunction `j^* ⊣ j_*`: on a K-injective complex `I`
the third vertex is the image of the mapping cone of `i^* I ⟶ i^* j_* j^* I`. Using `hW`, the first
morphism of these triangles identifies with `Li^*` of the unit of the derived adjunction
`Lj^* ⊣ Rj_*`, that is, with specialization. `chartSpecializationCone` is the resulting functorial
cone of specialization (`Langlands.Correspondence.Laumon.ChartSpecializationCone`).

- `isZero_chartConeTriangle_obj₃_iff`: the third vertex of `chartConeTriangle Λ f` at `K` is zero
  exactly when `chartSpecialization Λ f K : Li^* K ⟶ Ψ(K)` is an isomorphism. The triangle is
  distinguished, so its third vertex vanishes exactly when its first morphism is invertible
  (`Triangle.isZero₃_iff_isIso₁`). Under the identifications of its first two vertices with
  `Li^*` and `Ψ` (`chartConeTriangleπ₁Iso`, `chartConeTriangleπ₂Iso`), that first morphism is
  specialization (`chartConeTriangle_mor₁`).
- `isIso_chartSpecializationCone_map_mor₂`: for a distinguished triangle `T` of complexes on the
  chart, suppose specialization at `T₁[1]` is invertible. Then the functor of `chartSpecializationCone`
  sends `T.mor₂` to an isomorphism. This is `isIso_derivedConeTriangle_map_mor₂` of
  `Langlands.CategoryTheory.DerivedConeTriangleQuotient`, whose hypothesis is supplied by the
  previous item.

The lemmas are stated on the derived category of the total space `(traitNearbyModel ι f).total`
of the chart model, the source of the functor `Li^*`.

## The identity chart of the end trait

Let `T` be the henselian end trait over `k` with structural map `b`, rational closed point `i`,
identity chart `f = 𝟙 T` over `endStrictRingHom k`, and projection
`π = strictChartProjection` from the strict chart.

- `strictChartClosedPullbackShiftIso K`: the isomorphism
  `(Lπ^* Lb^* Li^* K)[1] ≅ Lπ^* Lb^* Li^* (K[1])` given by the shift compatibilities
  (`Functor.commShiftIso`) of the three derived pullbacks.
- `isIso_coneSystem_map_traitSpecializationQuotient`: let `S` be a system of functorial cones on
  the identity chart (`VanishingCyclesConeSystem`) whose cone at `Λ` is
  `chartSpecializationCone Λ f hW`. Let `K` be a complex on `T` with invertible restriction
  `Rb_* K ⟶ Li^* K` and invertible extension-by-zero map, so that the specialization triangle
  `Lb^* Li^* K ⟶ K ⟶ Dj_! C ⟶` (`traitSpecializationTriangle`) is defined. If specialization is
  invertible on `Lb^* Li^* (K[1])`, that is, `nearbySpecialization Λ f (traitClosedPullback Λ (K[1]))`
  is an isomorphism, then the map `S.toMaps.map Λ (Lπ^*(K ⟶ Dj_! C))` on vanishing cycles is an
  isomorphism.

  The proof applies `Lπ^*` to the specialization triangle. That triangle is distinguished
  (`traitSpecializationTriangle_distinguished` of
  `Langlands.Correspondence.Laumon.TraitSpecializationLocalization`), and `Lπ^*` is triangulated,
  so the image is distinguished. Its first vertex shifted, `(Lπ^* Lb^* Li^* K)[1]`, is isomorphic to
  `Lπ^* Lb^* Li^* (K[1])`, so specialization there is invertible by the hypothesis and
  `isIso_chartSpecialization_iff_of_iso` of
  `Langlands.Correspondence.Laumon.ChartSpecializationRestriction`. The previous lemmas
  then show that the cone functor sends `Lπ^*(K ⟶ Dj_! C)` to an isomorphism. The maps of
  `S.toMaps` are the cone maps conjugated by isomorphisms (`VanishingCyclesConeSystem.toMaps_map`).

The hypothesis on `Lb^* Li^* (K[1])` is the invertibility of specialization on a complex pulled back
from the closed point, for the shifted complex `K[1]`; the module does not prove it.

## Origin

The main theorem is analogous to the last step of the proof of
[Fu (2014), Lemma 4.1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf),
printed p. 113 (PDF p. 13). There, for the projections `p₁ : S ×_k P¹_(∞') ⟶ S` and
`p₂ : S ×_k P¹_(∞') ⟶ P¹_(∞')`, Fu applies to the distinguished triangle
`K' ⟶ K ⟶ j_! RΦ_η(K) ⟶` the functor `RΨ_η∞'(p₁^*(-) ⊗^L L_ψ(πt'))`: nearby cycles for `p₂`
after pulling back along `p₁` and tensoring with the Artin–Schreier sheaf. Since `L_ψ(πt')`
vanishes on `S ×_k ∞'`, the resulting triangle is identified with the corresponding triangle of
vanishing cycles `RΦ_η∞'(p₁^*(-) ⊗^L L_ψ(πt'))`. The first term vanishes by Laumon's (1.3.1.2),
because `K'` corresponds to a complex of constant sheaves on `S`, so the second morphism induces
an isomorphism.

This module proves the analogous statement for a different functor: the third vertex of the
functorial cone of specialization on the identity chart of the end trait, applied to the
specialization triangle `Lb^* Li^* K ⟶ K ⟶ Dj_! C ⟶`, whose first vertex plays the role of `K'`.
It does not use Laumon's vanishing result; the vanishing needed at the shifted first vertex is the
explicit hypothesis that specialization is invertible on `Lb^* Li^* (K[1])`.
