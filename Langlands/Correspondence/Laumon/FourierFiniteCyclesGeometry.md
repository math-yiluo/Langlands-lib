# The closed complement on the finite Fourier chart

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesGeometry`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.FourierFiniteCycles`,
`Langlands.Correspondence.Laumon.ClosedSupportStalk` and weil-conjectures'
`AlgebraicGeometry.Sites.ArtinVanishing.ProjectiveLine` and `.Infinity`. It proves the
scheme-theoretic facts about the strict finite Fourier chart that the comparison of Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil* (Publ.
Math. IHÉS 65, 1987), (2.3.2) uses.

## Notation

`k` is a field, `κ` a field over `k` and `a : κ`.

- `p = finiteFourierProjection k` is the proper projection `D × A' → A'`, where `D` is the
  projective line compactifying the source line `A`.
- `b = finiteFourierTargetTrait k κ a : S_a → A'` is the henselian trait at the target point `a`.
- `π = fourierTraitProjection p b` is the arithmetic model `(D × A') ×_{A'} S_a → S_a`.
- `q = fourierChartSpecialToArithmetic p b` is the map from the special fibre `D × s̄` of the
  strict chart of `π` to `D × A'`.
- `z` is the projection from that special fibre to the geometric special point `s̄`, and
  `bₛ : s̄ → A'` is the composite of the special point of the strict trait with the map of the
  strict trait to `A'`.
- `finiteFourierInfinity k : A' → D × A'` is the section at infinity, and
  `finiteFourierInfinityStrictPoint k a : s̄ → D × s̄` the point `(∞, s̄)`.
- `finiteFourierAffineSpecialOpen k a` is the open `A × s̄` of the special fibre.

## Statements

- `isPullback_finiteFourierChartSpecialToArithmetic`. The square `q, z, p, bₛ` is Cartesian:
  the special fibre `D × s̄` is the base change of `p` along `bₛ`.
- `isPullback_finiteFourierInfinityStrictPoint`. The square `bₛ, (∞, s̄), ∞, q` is Cartesian:
  the point `(∞, s̄)` is the preimage under `q` of the section at infinity.
- `isClosedImmersion_finiteFourierInfinityStrictPoint` (instance). The point `(∞, s̄)` is a
  closed immersion into `D × s̄`.
- `isCompl_finiteFourierInfinityStrictPoint_affineSpecialOpen`. The images of `(∞, s̄)` and of
  the open `A × s̄` in `D × s̄` are complementary.
- `quasiCompact_finiteFourierAffineSpecialOpen` (instance). The inclusion of `A × s̄` is
  quasi-compact.
- `isIso_strictChartStructure_id`. For any ring map `ι : A → R^nr` into the strict henselization,
  the structure map of the strict chart of the identity of `Spec A` is an isomorphism.
- `isIso_finiteFourierTargetPoint` (private). The geometric special point `s̄` of the identity
  chart of the trait is an isomorphism onto the special fibre of that chart.
- `isIso_finiteFourierInfinityCounit`. Let `C` be a complex on `D × s̄`, with any commutative
  condensed coefficient ring `Λ`, whose restriction to `A × s̄` is zero. Then the restriction to
  `(∞, s̄)` of the counit `L(c_s)^* R(c_s)_* C ⟶ C` of the special-fibre map
  `c_s = finiteFourierChartSpecialMap k a : D × s̄ → s̄` is an isomorphism.
- `isPullback_traitNearbyModelMap_special`. For a morphism `v : X₁ ⟶ X₂` of schemes over
  `Spec A` and `ι : A → R^nr`, the square formed by the special-fibre inclusions of the two
  strict charts, the induced map of special fibres and the induced map of strict charts is
  Cartesian.
- `isPullback_traitNearbyModelMap_geometricGeneric`. In the same situation, the square formed by
  the maps from the geometric generic fibres, the induced map of geometric generic fibres
  (`(traitNearbyModelMap ι v hv).generic`) and the map of strict charts is Cartesian.
- `isProper_finiteFourierChartMap` (instance). The map `finiteFourierChartMap k a` from the
  strict finite chart to the identity chart of the trait is proper.
- `isProper_finiteFourierChartStructure` (instance). The structure map of the strict finite
  chart is proper.

## Proofs

`isPullback_finiteFourierChartSpecialToArithmetic` pastes three pullback squares. These are the
special fibre of the strict chart, the strict chart over the trait and the arithmetic model over
`A'`.

`isPullback_finiteFourierInfinityStrictPoint`. The point `(∞, s̄)` followed by `z` is the
identity. With `finiteFourierInfinity_comp` this makes the outer square of
`bₛ, (∞, s̄) ≫ z, ∞ ≫ p, bₛ` a pullback along an identity (`IsPullback.of_id_snd`). The
commutativity `bₛ ≫ ∞ = (∞, s̄) ≫ q` comes from unfolding the point and
`strictResidue_comp_endStrictRingHom`. `IsPullback.of_bot` with the first statement concludes.

`isClosedImmersion_finiteFourierInfinityStrictPoint`. Closed immersions are stable under base
change, and the section at infinity of the projective line is a closed immersion.

`isCompl_finiteFourierInfinityStrictPoint_affineSpecialOpen`. By the second statement and
`Scheme.Pullback.range_snd`, the image of `(∞, s̄)` is the preimage under `q` of the image of
the section at infinity. That image is the complement of the affine chart
(`ProjectiveLine.range_infinity`). The affine chart is the image of the open immersion of the
compactification (`Scheme.Hom.opensRange_comp_of_isIso`). Preimage commutes with complements,
and `A × s̄` is the preimage of the affine chart.

`quasiCompact_finiteFourierAffineSpecialOpen`. The inclusion of the affine chart is
quasi-compact, and `A × s̄` is its restriction along `q` (`isPullback_morphismRestrict`).

`isIso_strictChartStructure_id`. The structure map is the second projection of the pullback of
an identity.

`isIso_finiteFourierTargetPoint`. The second projection `r` from the special fibre of the identity
chart to the special point is a base change of the isomorphism `isIso_strictChartStructure_id`.
The target point followed by `r` is the identity, so the target point is an isomorphism.

`isIso_finiteFourierInfinityCounit`. By `finiteFourierInfinityStrictPoint_comp` and
`isIso_finiteFourierTargetPoint`, `(∞, s̄) ≫ c_s` is an isomorphism. `isIso_closedSupport_counit`
(module `ClosedSupportStalk`) applies with the complementary pair of the fourth statement.

`isPullback_traitNearbyModelMap_special` and `isPullback_traitNearbyModelMap_geometricGeneric`
use one fact about fibre maps. For `u ≫ f₂ = f₁` and any `g`, the square formed by the first
projections of `f₁ ×_Y Z` and `f₂ ×_Y Z`, the induced map `pullback.map` and `u` is Cartesian.
This follows from the pasting lemma `IsPullback.of_right`. The special square is that fact at
`strictChartMap_structure`. The geometric generic square pastes two instances.

`isProper_finiteFourierChartMap`. The projection `p` is proper, so its base change `π` is proper.
The strict chart map is a base change of `π` (`isPullback_strictChartMap`).

`isProper_finiteFourierChartStructure`. By `strictChartMap_structure` the structure map is the
strict chart map followed by the structure map of the identity chart. The first is proper and
the second an isomorphism.
