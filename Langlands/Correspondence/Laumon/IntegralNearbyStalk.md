# The integral stalks of the nearby and vanishing cycles: finite generation

The module `Langlands.Correspondence.Laumon.IntegralNearbyStalk` proves finite generation of the
integral stalk cohomology of the nearby cycles `Ψ(B)` and of the vanishing cycles `Φ(B)` of a
strict chart at the lift of a rational point, assuming `FiniteNearbyVanishingStalkActionStatement`.
The proof uses the finiteness assertions for the nearby and vanishing stalks with coefficients
in a finite ring in which the characteristic of `k` is a unit.

The theorem `integralNearbyVanishingStalkReduction` proves
`IntegralNearbyVanishingStalkReductionStatement`. The proof follows the derived completeness,
reduction and integral stalk arguments in the section "The integral and rational levels" of
`NearbyCycleContinuity.md`. It uses `derivedCompleteSectionsFinite` to pass from finiteness
of the reduced cohomology to finite generation of the integral cohomology.

Let `k` be a field and `f : X ⟶ Spec (endRing k)` a locally finite type quasi-compact map.
For `ι : endRing k →+* endStrictRing k`, write `p : strictChart ι f ⟶ X` for
`strictChartProjection ι f`. In `traitNearbyModel ι f`, the map `i` is the closed immersion of
the special fibre. The map from the geometric generic fibre to the strict chart is the
projection to the ordinary generic fibre followed by its open immersion into the strict
chart. The model uses this morphism as `j` for derived direct image and as `ε` for derived
pullback.
`ℓ` is a prime, `E` a finite extension of `ℚ_ℓ` inside `PadicAlgCl ℓ`, `𝒪 = 𝒪_E`, and `red_n`
is the left derived extension of scalars along `integersModPowReduction Y ℓ E n` on a scheme `Y`.
For a point `x : Spec F ⟶ strictChartSpecial ι f`, `π : Spec F ⟶ Spec ℤ` is `toSpecZ`.

## Declarations

`isNoetherian_of_endRing_chart` shows that `X` is noetherian because it is of finite type
over the noetherian scheme `Spec (endRing k)`.

Derived completeness (`derivedCompleteIntegers ℓ E Y`, weil-conjectures), for a derived complete
`B` on `X`:

- `derivedCompleteIntegers_chart`: `Li^* Lp^* B` and the nearby cycles
  `chartNearbyCycles 𝒪 ι f B = Li^* Rj_* Lε^* Lp^* B` are derived complete;
- `derivedCompleteIntegers_vanishingCycles`: the vanishing cycles `vanishingCycles 𝒪 f B` are
  derived complete;
- `derivedCompleteIntegers_arithmeticNearbyStalkSections` and
  `derivedCompleteIntegers_vanishingStalkSections`: the complexes `Rπ_* Lx^* Ψ(B)` and
  `Rπ_* Lx^* Φ(B)` on `Spec ℤ` are derived complete.

Reduction isomorphisms, for `n : ℕ`:

- `pointSectionsReductionIso`: `red_n (Rπ_* Lx^* C) ≅ Rπ_* Lx^* (red_n C)` for a complex `C` of
  `𝒪`-modules on any scheme `Y` and any point `x : Spec F ⟶ Y`;
- `arithmeticNearbyStalkSectionsReductionIso`: `red_n (Rπ_* Lx^* Ψ(B)) ≅ Rπ_* Lx^* Ψ(red_n B)`,
  where the right side is the nearby cycles with coefficients `𝒪/ℓⁿ`;
- `specialPullbackReductionIso`: `red_n (Li^* Lp^* B) ≅ Li^* Lp^* (red_n B)`;
- `specialPointSectionsReductionIso`: `red_n (Rπ_* Lx^* Li^* Lp^* B) ≅ Rπ_* Lx^* Li^* Lp^* (red_n B)`.

Finiteness.

- `moduleFinite_nearbyStalkCohomology_of_finite`: given a derived complete `B` and a point
  `x`, if every `Hʲ` of the nearby stalk of `red_(m+1) B` at
  `x` is finite, then every `Hⁿ` of the integral nearby stalk of `B` at `x` is finitely generated
  over `Γ 𝒪̲_E`.
- `isUnit_ringChar_integersModPow`: for a finite field `k` with `ringChar k ≠ ℓ`, the
  characteristic of `k` is a unit in `𝒪/ℓⁿ`.
- `finite_pointStalkCohomology_specialPullback`: for any commutative condensed ring object `Λ`,
  `Hⁿ⁺¹` of the stalk of `Li^* Lp^* B` at `x` is finite when `Hⁿ` of the stalk of `Φ(B)` and
  `Hⁿ⁺¹` of the stalk of `Ψ(B)` are.
- `moduleFinite_nearbyStalkCohomology_integral` and
  `moduleFinite_vanishingStalkCohomology_integral`: for a finite field `k`, a prime
  `ℓ ≠ ringChar k`, a rational point `x₀` of `X` over the closed point, and a derived complete,
  bounded constructible `B`, every `Hⁿ` of the integral stalks of `Ψ(B)` and of `Φ(B)` at the
  lift `rationalStrictChartPoint x₀ hx₀` is finitely generated over `Γ 𝒪̲_E`,
  assuming `FiniteNearbyVanishingStalkActionStatement`.
- `integersModPowReduction_map_distinguished`: `red_n` maps distinguished triangles to
  distinguished triangles.

## Proofs

The proof uses `isNoetherian_of_locallyOfFiniteType` (weil-conjectures) for `f` and
the results in `StrictChartNoetherian` for the strict chart, its special fibre
and its geometric generic fibre. The noetherianity proofs give the quasi-compactness
and quasi-separatedness required for the derived completeness lemmas.

Derived completeness. The weil-conjectures lemmas
`derivedCompleteIntegers_leftDerivedUpperStar_obj` (derived pullback along a morphism of
quasi-compact quasi-separated schemes) and `derivedCompleteIntegers_rightDerivedLowerStar_obj`
(derived direct image) give completeness of `Lp^* B`, `Li^* Lp^* B` and
`Li^* Rj_* Lε^* Lp^* B`. The vanishing cycles are the third vertex of the chosen triangle
`Li^* Lp^* B ⟶ Ψ(B) ⟶ Φ(B) ⟶`; after rotation, `derivedCompleteIntegers_ext₂` and
`derivedCompleteIntegers_shift` give completeness of `Φ(B)`. The stalk sections on `Spec ℤ` are
again a derived pullback followed by a derived direct image.

Reduction isomorphisms. `pointSectionsReductionIso` composes the base change
`derivedLowerStarIntegersModPowReduction` along `π`, an isomorphism by
`isIso_derivedLowerStarIntegersModPowReduction`, with the pullback comparison
`integersModPowReductionUpperStarIso` along `x`. `arithmeticNearbyStalkSectionsReductionIso`
composes it with the coefficient-change map of the nearby cycles
`nearbyCyclesCoefficientMap` along `𝒪 ⟶ 𝒪/ℓⁿ`, an isomorphism by `nearbyCyclesReduction`
(module `Langlands.Correspondence.Laumon.NearbyCyclesReductionProof`, the proof of
`NearbyCyclesReductionStatement`). `specialPullbackReductionIso` composes
`integersModPowReductionUpperStarIso` along `i` and along `p`, and
`specialPointSectionsReductionIso` composes it with `pointSectionsReductionIso`.

`moduleFinite_nearbyStalkCohomology_of_finite` applies `derivedCompleteSectionsFinite`
on `Z = Spec ℤ` to `Y = Rπ_* Lx^* Ψ(B)`: it is derived complete, and the finiteness hypothesis is
transported along the cohomology of `RΓ` applied to `arithmeticNearbyStalkSectionsReductionIso`.

`isUnit_ringChar_integersModPow`. The characteristic `p` of `k` is a prime different from `ℓ`, so
`p` is coprime to `ℓⁿ` and is a unit in `ZMod (ℓⁿ)`; its image under `ZMod (ℓⁿ) → 𝒪/ℓⁿ` is a
unit.

`finite_pointStalkCohomology_specialPullback`. Apply `Lx^*` and then `Rπ_*` to the chosen
triangle `Li^* Lp^* B ⟶ Ψ(B) ⟶ Φ(B) ⟶` (`chosenCoconeTriangle_distinguished`), and use
`finite_homology_rightDerivedFunctor_obj₁_of_distTriang` with `G` the coefficient sections on
`Spec ℤ`.

`moduleFinite_nearbyStalkCohomology_integral`. The reductions `red_(m+1) B` are bounded
constructible (`boundedConstructible_derivedExtendScalars_integersModPowReduction`, which uses
that `X` is a noetherian space), the coefficient ring `𝒪/ℓ^(m+1)` is finite and the
characteristic of `k` is a unit in it, so the first clause of
`FiniteNearbyVanishingStalkActionStatement` gives the finiteness hypothesis of
`moduleFinite_nearbyStalkCohomology_of_finite`.

`moduleFinite_vanishingStalkCohomology_integral` applies `derivedCompleteSectionsFinite`
to `Y = Rπ_* Lx^* Φ(B)`, derived complete by `derivedCompleteIntegers_vanishingStalkSections`.
For the finiteness of `Hʲ RΓ(red_(m+1) Y)`, reduce the image under `Rπ_* Lx^*` of the chosen
triangle of `B` (`integersModPowReduction_map_distinguished`): the reduced triangle has vertices
`red(Rπ_* Lx^* Li^* Lp^* B)`, `red(Rπ_* Lx^* Ψ(B))`, `red Y`, so by
`finite_homology_rightDerivedFunctor_obj₃_of_distTriang` it suffices that `Hʲ` of the second
vertex and `Hʲ⁺¹` of the first are finite. Through `arithmeticNearbyStalkSectionsReductionIso`
the second is the nearby stalk of `red_(m+1) B`, finite by the first clause of
`FiniteNearbyVanishingStalkActionStatement`. Through `specialPointSectionsReductionIso` the first
is the stalk of `Li^* Lp^* (red_(m+1) B)`, finite by `finite_pointStalkCohomology_specialPullback`
from the finiteness of the nearby stalk (first clause) and of the vanishing stalk (the system of
the second clause) of `red_(m+1) B`. These comparisons identify the two cohomology groups
needed for the finiteness argument.

`integralNearbyVanishingStalkReduction` combines the integral nearby and vanishing results.
