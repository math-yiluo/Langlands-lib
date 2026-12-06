# The local Fourier transform `F^(∞,0')` of the trivial line

## Statement

Let `k` be a finite field, `ℓ` a prime different from its characteristic and `ψ ≠ 1`
an additive character of `k`. The main theorem
`localFourierTrivialInfinityZero_isEquivariantlyIsomorphic` takes two hypotheses:

- `LocalFourierChartComparisonStatement` (Laumon's Lemme (2.4.2.1));
- `FourierFiniteVanishingCyclesStatement` (Laumon's Proposition (2.3.2.1)).

Under these hypotheses, the degree-one nearby stalk defining `F^(∞,0')(𝟙)`, with its
action `localFourierNearbyStalkAction ℓ ψ .infinityZero (localFourierInput ℓ
(ProEtale.LisseSheaf.unit ℓ))`, is equivariantly isomorphic (`IsEquivariantlyIsomorphic`)
to `endGenericStalkAction k ℓ .dualZero (ProEtale.tateTwistDerived (puncturedEnd k
.dualZero) ℓ (-1))`, the generic stalk of the Tate twist `E(-1)` on the punctured trait
at `0'` with its arithmetic action. This is the second trivial-line clause of
`LocalFourierTameNearbyCharacterStatement`, in exactly the form stated there. The
theorem is a reduction: it proves the equivariant identification from the two
hypotheses and does not prove them.

## Contents

General lemmas (section `Abstract`), for a chart `f : X ⟶ Spec A` over `ι : A →+*
endStrictRing k`:

- `comp_app_naturality_aux`: naturality of a composite `π_{P B} ≫ I(ε_B)` built from
  natural transformations `π : I ⋙ S ⟶ G ⋙ I` and `ε : P ⋙ G ⟶ P`.
- `specialFibreAction_naturality`: for a map `g : B ⟶ B'`, the restriction
  `Li^* Lp^* g` to the strict special fibre intertwines the special-fibre actions
  `specialFibreAction` of `B` and `B'`.
- `specialFibreAction_comp_nearbySpecialization`: the specialization map
  `nearbySpecialization` intertwines `specialFibreAction` with `nearbyCyclesAction`.
- `shiftedSemilinear_eq_comp`: `shiftedSemilinear U Y a` is the shift comparison of `U`
  followed by the shift of `a`.
- `isIso_map_shift_map`: a functor applied to the shift of an isomorphism is an
  isomorphism.
- `shiftedActionMaps_comp_shift_map`: the shift of a map intertwining two families of
  semilinear maps intertwines the shifted families `shiftedActionMaps`.

On the end trait (section `EndChart`), for a chart `f : X ⟶ Spec (endRing k)`:

- `shiftedSpecialTriangleAction_eq_shiftedActionMaps`: the shifted special action
  `shiftedSpecialTriangleAction` is `shiftedActionMaps` of `specialTriangleAction` with
  shift `1`.
- `specialTriangleAction_comp_map`, `specialTriangleAction_comp_nearbySpecialization`:
  the two intertwining properties above for `specialTriangleAction`.

On the identity chart of the end trait (section `IdentityChart`); here `Lb^* Li^* B` is
`traitClosedPullback Λ B`, the pullback to the trait of the restriction of `B` to the
closed point:

- `isIso_specialPullback_traitSpecializationMap`: if `traitSectionsRestriction Λ B` is
  invertible, the restriction to the strict special fibre of the specialization arrow
  `traitSpecializationMap Λ B h : Lb^* Li^* B ⟶ B` is invertible.
- `vanishingStalk_isEquivariantlyIsomorphic_shiftedSpecialStalk`: for an equivariant
  system `T` of vanishing-cycles maps and a complex `B` with zero nearby cycles, the
  degree `n` stalk at the closed point of `vanishingCycles B`, with the action of `T`,
  is equivariantly isomorphic to the degree `n` stalk of the shifted special fibre of
  `B`, with the shifted special action.
- `shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic`: if
  `traitSectionsRestriction Λ B` is invertible, the specialization arrow identifies the
  degree `n` stalks of the shifted special fibres of `Lb^* Li^* B` and of `B`, with
  their shifted special actions.
- `shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic_endGenericStalkAction`:
  for `B` bounded constructible and an isomorphism `c` from the restriction of
  `Lb^* Li^* B` to the punctured trait at an end `e` to a complex `C`, the degree `-1`
  stalk of the shifted special fibre of `Lb^* Li^* B` is equivariantly isomorphic to
  `endGenericStalkAction k ℓ e C`.
- `vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction_of_closedSupport`:
  for an equivariant system `T` and a bounded constructible `B` with zero restriction
  to the punctured trait and zero nearby cycles, and `c` as above, the degree `-1`
  stalk at the closed point of `vanishingCycles B`, with the action of `T`, is
  equivariantly isomorphic to `endGenericStalkAction k ℓ e C`.

The trivial input (section `Trivial`):

- `constantLineShift k ℓ`: the shifted constant line `𝟙[1]` on the affine line, as a
  bounded constructible complex.
- `isZero_trivialFourierTarget_punctured`: for `ψ ≠ 1`, the pullback to the punctured
  trait at `0'` of the transform of `𝟙[1]` (through the finite target trait at `0`)
  vanishes.
- `boundedConstructible_trivialFourierTarget`: the pullback of that transform to the
  trait at `0'` is bounded constructible.
- `nonempty_trivialFourierTargetClosedPullbackIso`: the restriction to the punctured
  trait at `0'` of `Lb^* Li^* B`, for `B` the pullback of the transform of `𝟙[1]` to the
  trait at `0'`, is isomorphic to `tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1)`.
- `localFourierTrivialInfinityZero_isEquivariantlyIsomorphic`: the main theorem stated
  above.

## Proofs

`comp_app_naturality_aux` combines the naturality squares of `ε` at `g` and of `π` at
`P g`. `specialFibreAction_naturality` unfolds `specialFibreAction`, which is the
component of the pullback-square comparison followed by the image of the inverse of a
pullback composition isomorphism, and applies `comp_app_naturality_aux`.
`specialFibreAction_comp_nearbySpecialization` rewrites with the Library's equivariance
`nearbySpecialization_nearbyCyclesAction`; after unfolding, both sides are the same
composite up to associativity. In both proofs the local tactic `generalize_closed_app`
replaces the closed applications of `leftDerivedUpperStarCompOfEq` and
`pullbackSquareComparison` in the goal by variables, so that the kernel checks the
remaining argument with these abstract natural transformations in place of the
concrete ones. `shiftedSemilinear_eq_comp` holds by definition, in an arbitrary
category. `shiftedActionMaps_comp_shift_map` unfolds `shiftedActionMaps`, uses the
hypothesis on the unshifted maps and the naturality of the shift comparison
(`Functor.commShiftIso_hom_naturality`).

`shiftedSpecialTriangleAction_eq_shiftedActionMaps` composes `shiftedSemilinear_eq_comp`,
instantiated at the explicitly given functor, complex and map, with the unfolding of
`shiftedActionMaps`. The explicit instantiation keeps both sides of the final
comparison in the same elaborated form, so that the kernel compares them argument by
argument. The intertwining lemmas for `specialTriangleAction` are the general ones,
since `specialTriangleAction` is `specialFibreAction` on the end trait.

`isIso_specialPullback_traitSpecializationMap` uses the Library's
`isIso_closedPullback_traitSpecializationMap`: the arrow restricts to an isomorphism at
the closed point. The strict special fibre maps to the trait through the closed point
(`traitStrictSpecial_projection`), so the pullback composition isomorphisms transport
invertibility.

`vanishingStalk_isEquivariantlyIsomorphic_shiftedSpecialStalk` identifies the vanishing
cycles with the third object of `chartVanishingTriangle`
(`rationalStalk_isEquivariantlyIsomorphic_congr`, module
`LocalFourierKummerInfinityZero`). The third morphism of the triangle, to the shifted
first object, has invertible stalk at the closed point because the nearby cycles vanish
(`isIso_pointMap_vanishingTriangle_mor₃`). It intertwines the action of `T` with
`shiftedSpecialTriangleAction` (`vanishingToShiftedSpecial_semilinear`, with the first
condition of `T.IsEquivariant`); after the rewriting by
`shiftedSpecialTriangleAction_eq_shiftedActionMaps`,
`rationalStalk_isEquivariantlyIsomorphic_of_isIso` applies.

`shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic` applies
`rationalStalk_isEquivariantlyIsomorphic_of_isIso` to the shift of the restricted
specialization arrow, invertible by `isIso_specialPullback_traitSpecializationMap` and
`isIso_map_shift_map`, and intertwining by `specialTriangleAction_comp_map` and
`shiftedActionMaps_comp_shift_map`.

`shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic_endGenericStalkAction`
composes three equivariant isomorphisms. First, the shift of the specialization map of
`Lb^* Li^* B` is invertible, by the Library's
`isIso_nearbySpecialization_traitClosedPullback` (module
`TraitClosedPullbackSpecialization`, which needs `B` bounded constructible). It is
intertwining by `specialTriangleAction_comp_nearbySpecialization` and
`shiftedActionMaps_comp_shift_map`. Second, the nearby cycles of the shift are the
shifted nearby cycles (`chartNearbyCyclesShiftIso`, equivariant by
`nearbyCyclesAction_shift`). Third, `nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction`
(module `NearbyGenericStalk`) applies to `(Lb^* Li^* B)[1]`, whose restriction to the
punctured trait is `C[1]` through `c` and the shift compatibility of pullback.

`vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction_of_closedSupport`
first obtains that `traitSectionsRestriction Λ B` is invertible from the vanishing of
the restriction of `B` to the punctured trait (`isIso_traitSectionsRestriction_of_isZero`),
and then chains the three preceding lemmas.

`isZero_trivialFourierTarget_punctured` starts from the vanishing of the restriction of
the transform of `𝟙` to the punctured line (`isZero_arithmeticFourier_constant_punctured`),
passes to `𝟙[1]` by the shift compatibility of the transform
(`arithmeticFourierShiftOneIso`), and rewrites the composite of the punctured trait at
`0'` with the finite target trait as a map factoring through the punctured line.
`boundedConstructible_trivialFourierTarget` is the stability of bounded constructible
complexes under pullback. `nonempty_trivialFourierTargetClosedPullbackIso` uses the
Library's computation of the fibre at the origin of the transform of `𝟙`
(`arithmeticFourier_constant_originFibre`), shifted to `𝟙[1]`: the restriction of `B` to
the closed point is the Tate twist `E(-1)` on `Spec k`. Its pullback to the punctured
trait at `0'` through the base `Spec k` is the Tate twist there, because Tate twists
are compatible with pullback (`upperStarTateTwistDerivedIso`).

The main theorem applies
`localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative` (module
`LocalFourierInfinityZeroTransfer`) to `constantLineShift k ℓ` with the representative
`constantShiftInfinityRepresentative ℓ` (module `LocalFourierTrivialInfinityVanishing`).
This gives a system `T` with `T.IsSystem` and an equivariant isomorphism from the nearby
stalk to `finiteFourierTargetStalkAction ℓ ψ 0 T K`. That action is the stalk action on
`finiteFourierTargetVanishingCycles`, which is `vanishingCycles` on the identity chart,
by the congruence lemma. The proof concludes with
`vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction_of_closedSupport`, using
the equivariance of `T` contained in `T.IsSystem`,
`boundedConstructible_trivialFourierTarget`, `isZero_trivialFourierTarget_punctured`,
the vanishing of the nearby cycles at `0'` of the transform of `𝟙[1]`
(`isZero_finiteFourierTargetNearby_constantShift`, module `FourierConstantFiniteNearby`)
and the isomorphism of `nonempty_trivialFourierTargetClosedPullbackIso`.

The module removes the local instances `compactInternalHasDerivedCategory`,
`compactInternalDerivedCategory`, `compactInternalDerivedMonoidal` and
`compactInternalDerivedMonoidalStruct`, as other modules of the Library do, so that the
derived categories carry the same category structure as in the modules whose lemmas it
applies. Three theorems of section `IdentityChart` raise the heartbeat limit to
`1000000`.

## Source

Laumon (1987), Proposition (2.5.3.1)(i), printed p. 165, states
`F^(∞,0')(Q_ℓ) ≅ Q_ℓ(-1)` for the trivial module. Its proof, printed p. 166, uses the
Fourier transform of the constant sheaf, `Q_ℓ` at the origin twisted by `(-1)` and
shifted by `[-1]` ((1.2.3.1)), and reads `F^(∞,0')` off the vanishing cycles at `0'` of
that transform through (2.3.2.1), (2.3.3.1) and (2.4.2.1). This module follows that
route for the input `𝟙[1]`, with the arithmetic actions. The transform of `𝟙[1]` is
supported at the origin, so its nearby cycles at `0'` vanish and its vanishing cycles
are its shifted special fibre. The Galois action on the special fibre is identified
with the action on the generic stalk of `E(-1)` through the specialization arrow of the
trait and the specialization map of the complex pulled back from the closed point; this
comparison is not spelled out by Laumon and is derived here.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
