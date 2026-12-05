# Specialization on the closed pullback of the origin trait

This module works on the henselian end trait `T` with origin `FourierEnd.zero`
over a finite field `k`, with structural map `b : T ⟶ Spec k`, rational closed
point `i : Spec k ⟶ T` and generic open immersion `j : η ⟶ T`. The identity
chart is the chart `𝟙 T` of `TraitSpecialization`, with strict henselization
`endStrictRingHom k`. Its strict chart `T^nr` comes with the projection
`π : T^nr ⟶ T` (`strictChartProjection`) and the closed immersion `i^nr` of
its special fibre (`(traitNearbyModel ι f).i`); these differ from the
arithmetic closed point `i`. For a complex `B` on `T`, the specialization map
`nearbySpecialization` goes from `L(i^nr)^* Lπ^* B` to the nearby cycles
`Ψ(Lπ^* B)` (`chartNearbyCycles`). Coefficients are `ℚ̄_ℓ`
(`Profinite.padicAlgClRingObj ℓ`) for a prime `ℓ` different from the
characteristic of `k`.

The module proves the two clauses of `IsTraitSpecializationTriangle` about
vanishing cycles on the identity chart: specialization is invertible on the
closed pullback `Lb^* Li^* K`, and the quotient map of the specialization
triangle induces an isomorphism on vanishing cycles for the system
`chartConeMaps`.

## Specialization on pullbacks from the closed point

- `isIso_nearbySpecialization_endTraitBase`: for a bounded constructible
  complex `C` on `Spec k`, the specialization map
  `L(i^nr)^* Lπ^* B ⟶ Ψ(Lπ^* B)` of the identity chart is an isomorphism at
  `B = Lb^* C`. The proof:
  1. The identity chart is smooth, separated and quasi-compact over the trait,
     so specialization of the tensor unit is invertible
     (`isIso_strictChart_unit_of_smooth`).
  2. Every bounded constructible complex on `Spec k` is dualizable
     (`ProEtale.CondensedRing.isDualizable_point`), so `C` lies in the
     triangulated envelope of the dualizable complexes.
  3. `isIso_chartSpecialization_of_triangEnvelope_isDualizable`, applied with
     `Y` the point `Spec k` and `p` the composite of the strict chart
     projection with `b`, shows that specialization is invertible on the
     pullback of `C` along `p`.
  4. The pullback along the composite is isomorphic to the pullback along the
     chart projection of `Lb^* C` (`leftDerivedUpperStarComp`), and
     invertibility of specialization depends only on the isomorphism class of
     the complex (`isIso_chartSpecialization_iff_of_iso`).
- `isIso_nearbySpecialization_traitClosedPullback`: the case `C = Li^* K`,
  that is `B = Lb^* Li^* K`, for a bounded constructible complex `K` on `T`,
  since derived pullback preserves bounded constructible complexes
  (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`). This is the
  fourth clause of `IsTraitSpecializationTriangle`.
- `traitClosedPullbackNearbyIso`: the specialization map of `Lb^* Li^* K` as
  an isomorphism.

## Vanishing cycles of the quotient map

- `isIso_chartConeMaps_map_traitSpecializationQuotient`: for a bounded
  constructible complex `K` on `T` with invertible restriction
  `Rb_* K ⟶ Li^* K` and invertible specialization extension, the vanishing
  cycles map `chartConeMaps.map` of the identity chart sends the pullback to
  the strict chart of the quotient map `K ⟶ Dj_! C` of the specialization
  triangle to an isomorphism. The cone of `chartConeMaps` is by definition the
  cone of specialization of the identity chart, so
  `isIso_coneSystem_map_traitSpecializationQuotient` applies; its remaining
  hypothesis, invertible specialization on `Lb^* Li^* (K[1])`, is the previous
  result for the shift `K[1]`, which is bounded constructible because bounded
  constructible complexes form a triangulated subcategory
  (`isTriangulated_boundedConstructible_padicAlgClRingObj`). This is the
  fifth clause of `IsTraitSpecializationTriangle` for the system
  `chartConeMaps`, which satisfies `IsSystem` by `chartConeMaps_isSystem`.

## Source

In the proof of
[Fu (2014), Lemma 4.1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf),
printed pp. 112–113, the complex `K'` attached to the triple
`(K_s̄, K_s̄, id)` is pulled back from the residue field: it is geometrically
constant, the action of `Gal(η̄/η)` on its generic entry is inflated from the
residue action of `Gal(s̄/s)` on `K_s̄`, and its specialization map is the
identity of `K_s̄`. The distinguished triangle `K' ⟶ K ⟶ j_! RΦ_η(K) ⟶`
identifies vanishing cycles of `K` with those of `j_! RΦ_η(K)` because those
of `K'` vanish. Fu uses this for the vanishing cycles of the projection `p₂`
after pullback along `p₁` and twisting by `L_ψ(πt)`. The module uses it for the
identity chart of the trait, where the vanishing cycles of `K'` are the cone of
its specialization map, the identity in the description by triples. Here
`Lb^* Li^* K` plays the role of `K'`; it keeps the residue Galois action of
`Li^* K`, and its specialization map is shown invertible by the dévissage
above rather than by the description by triples.
