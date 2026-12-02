# Restriction of chart specialization to open subcharts

The module `Langlands.Correspondence.Laumon.ChartSpecializationRestriction` shows that the
specialization maps and vanishing cycles of the strict charts of
`Langlands.Correspondence.Laumon.NearbySpecialization` and
`Langlands.Correspondence.Laumon.VanishingCycles` are compatible with restriction to an open
subchart. It is the classical fact that nearby cycles commute with smooth, in particular open,
base change on the source (SGA 7 XIII, (2.1.7.2), printed p. 101), in the form needed for
strict charts.

## Notation

For a ring `A`, a map `ι : A →+* endStrictRing k` and a chart `f : X ⟶ Spec A`, `X^nr` is the
strict chart `strictChart ι f`, `i` the inclusion of its geometric special fibre
`strictChartSpecial ι f`, `j` the inclusion of its geometric generic fibre, and
`chartSpecialization Λ f K : Li^* K ⟶ Ψ(K)` the specialization map of a complex `K` on `X^nr`.
A morphism `u : X₁ ⟶ X₂` with `u ≫ f₂ = f₁` induces maps `strictChartMap ι u hu` of strict
charts, `strictChartSpecialMap ι u hu` of special fibres and `traitNearbyGenericMap ι u hu` of
geometric generic fibres (defined in `Langlands.Correspondence.Laumon.IsolatedNearbyCycles`).

## Cartesian squares

- `isPullback_pullbackMap_fst`: for `m : X₁ ⟶ X₂` over `S` and `q : T ⟶ S`, the base change
  `X₁ ×_S T ⟶ X₂ ×_S T` and `m` form a Cartesian square with the first projections. The proof
  pastes the square with the Cartesian square of `X₂ ×_S T` over `S` and uses the
  cancellation of Cartesian squares (`IsPullback.of_right`).
- `opensRange_eq_preimage_of_isPullback`: in a Cartesian square of open immersions over an open
  immersion `m`, the range of the top arrow is the preimage of the range of `m`. The square is
  identified with the chosen pullback, whose first projection has this range.
- `StrictChartFibreSquares` provides the Cartesian squares of the induced special-fibre and
  geometric generic-fibre maps with the inclusions of the fibres
  (`isPullback_strictChartSpecialMap` and `isPullback_traitNearbyGenericMap`).

## Open restriction

- `isIso_iff_of_comm_sq`: in a commutative square whose vertical arrows are isomorphisms, the
  top arrow is an isomorphism if and only if the bottom arrow is.
- `isZero_leftDerivedUpperStar_comp_iff`: for an isomorphism `e`, the derived pullback along
  `e ≫ g` kills a complex if and only if the derived pullback along `g` does, by the
  composition isomorphisms of derived pullbacks.
- `isZero_upperStar_chartVanishingCycles_iff`: the derived pullback along `g` of the vanishing
  cycles `chartVanishingCycles Λ f K` is zero if and only if the derived pullback along `g` of
  the specialization map of `K` is an isomorphism. The derived pullback is a triangulated
  functor, so it carries the chosen distinguished triangle on the specialization map to a
  distinguished triangle, whose third vertex vanishes exactly when its first morphism is
  invertible.
- `isIso_chartSpecialization_iff_of_iso`: for isomorphic complexes `K ≅ K'` on `X^nr`, the
  specialization map of `K` is an isomorphism if and only if that of `K'` is, by naturality of
  the specialization map (`chartSpecialization_naturality`).
- `isOpenImmersion_strictChartSpecialMap`: if `u` is an open immersion, so is the induced map of
  special fibres, as a base change of the open immersion `strictChartMap ι u hu`.
- `isIso_map_chartSpecialization_iff`: for an open immersion `u`, the derived pullback along
  `strictChartSpecialMap ι u hu` of the specialization map of `K` on `X₂^nr` is an isomorphism if
  and only if the specialization map of the derived pullback of `K` to `X₁^nr` is one. The two
  maps form a commutative square with the pullback exchange maps
  (`chartSpecialization_pullbackExchange`); the exchange map of nearby cycles is invertible for
  an open immersion of models whose generic-fibre square is Cartesian
  (`NearbyCyclesModel.isIso_pullbackExchange_of_isOpenImmersion`), and the exchange map of the
  special fibres is invertible as a composite of composition isomorphisms.
- `isZero_upperStar_vanishingCycles_iff`: let `u : X₁ ⟶ X₂` be an open immersion over `Spec A`
  and `V` the open of the special fibre of `X₂^nr` that is the range of the special-fibre map
  induced by `u`. Then for a complex `B` on `X₂` the restriction of the vanishing cycles
  `vanishingCycles Λ f₂ B` to `V` is zero if and only if the specialization map
  `nearbySpecialization Λ f₁ (Lu^* B)` is an isomorphism. Let `e` be the isomorphism from the
  special fibre of `X₁^nr` onto `V`. The special-fibre map factors as `e.hom ≫ V.ι`, and
  pullback along `e.hom` detects zero objects. The previous results reduce the claim to the
  specialization map of the pullback of `B^nr` to `X₁^nr`. This complex is isomorphic to the
  pullback of `Lu^* B` to `X₁^nr` because
  `strictChartMap ι u hu` followed by the projection of `X₂^nr` is the projection of `X₁^nr`
  followed by `u`.

## Source

P. Deligne, *Le formalisme des cycles évanescents*, SGA 7 II, Exposé XIII, (2.1.7.2), printed
p. 101: the base change map `f^* RΨ ⟶ RΨ f^*` of the nearby cycles is an isomorphism for a
smooth (in particular an open) morphism `f` of schemes over the trait. The module proves the case of open immersions in the Library's pro-étale setting,
from the corresponding statement for nearby-cycles models in the Weil conjectures package.
