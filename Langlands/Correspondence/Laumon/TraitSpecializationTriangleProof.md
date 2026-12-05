# Proof of the arithmetic specialization triangle on the origin trait

Module `Langlands.Correspondence.Laumon.TraitSpecializationTriangleProof`,
namespace `Langlands.Henniart.Laumon`. The theorem
`traitSpecializationTriangleExists` proves `TraitSpecializationTriangleStatement`
of `Langlands.Correspondence.Laumon.TraitSpecialization`, in universe `u`.

## Setting

Let `k` be a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, and
`Λ = Profinite.padicAlgClRingObj ℓ`, the condensed ring `ℚ̄_ℓ`. `T` is the
henselian end trait with origin `FourierEnd.zero` over `k`. Its structural map
is `b : T ⟶ Spec k` (`endTraitBase`), its rational closed point is `i`
(`endClosedPoint`), and its generic open immersion is `j : η ⟶ T`
(`puncturedEndToTrait`). The statement asks for a vanishing-cycles system `S` on
the identity chart of `T`, together with four properties. The proof takes
`S = chartConeMaps (ι := endStrictRingHom k) (𝟙 T)`, the system of functorial
cones of specialization on the identity chart.

## The proof

The proof only assembles results proved in other modules.

1. **The system.** `chartConeMaps_isSystem` (module
   `LocalFourierExactReduction`) shows that `S` is a vanishing-cycles system.
2. **The generic fibre comparison.** For every complex `D` on `η`,
   `isTraitGenericFibreComparison` (module `TraitGenericFibreAction`) shows
   that the geometric generic fibre comparison is invertible and intertwines
   the actions of `Gal(endGenericClosure k/endField k)`. The bounded
   constructibility hypothesis on `D` is not needed.
3. **The two invertibilities.** Let `K` be a bounded constructible complex on
   `T`.
   - The restriction `Rb_* K ⟶ Li^* K` (`traitSectionsRestriction`) is
     invertible. This is
     `isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing`
     (module `TraitSectionsRestriction`) applied to
     `traitLowerShriekSectionsVanishing` (module `TraitLowerShriekVanishing`),
     which shows that `Rb_*` kills every extension by zero from `η`. This
     holds for every `K`.
   - The extension-by-zero map `Dj_! C ⟶ cone` (`traitSpecializationExtension`)
     is invertible by `isIso_traitSpecializationExtension_of_isCompl` (module
     `TraitSpecializationLocalization`), because the images of `i` and `j` are
     complementary (`isCompl_endClosedPoint_puncturedEndToTrait`).
4. **The triangle.** The six conjuncts of `IsTraitSpecializationTriangle` are:
   - the triangle `Lb^* Li^* K ⟶ K ⟶ Dj_! C ⟶` is distinguished:
     `traitSpecializationTriangle_distinguished`;
   - `Li^*` of the first arrow is the identification
     `Li^* Lb^* Li^* K ≅ Li^* K`:
     `leftDerivedUpperStar_map_traitSpecializationMap` (module
     `TraitSpecializationAdjunction`);
   - the generic cone `C` is bounded constructible:
     `boundedConstructible_traitSpecializationGenericCone` (module
     `TraitSpecializationFibres`);
   - specialization on the identity chart is invertible on `Lb^* Li^* K`:
     `isIso_nearbySpecialization_traitClosedPullback` (module
     `TraitClosedPullbackSpecialization`);
   - the quotient map `K ⟶ Dj_! C` induces an isomorphism on the vanishing
     cycles of `S`: `isIso_chartConeMaps_map_traitSpecializationQuotient`
     (same module);
   - the second arrow of the vanishing triangle of `Dj_! C` on the identity
     chart is invertible:
     `isIso_chartVanishingTriangle_mor₂_openImmersionLowerShriek` (module
     `TraitSpecializationFibres`).
5. **Naturality.** For a map `g : K ⟶ K'` and the given invertibility
   witnesses, `isTraitSpecializationNatural` (module
   `TraitSpecializationLocalization`) gives a map of specialization triangles
   whose first component is `Lb^* Li^* g` and whose second component is `g`.

## Source

Fu, *A Thom–Sebastiani theorem in characteristic p* (2014), Lemma 4.1 and its
proof, printed pp. 112–113, constructs the triangle `K' ⟶ K ⟶ j_! RΦ_η(K) ⟶` on
a henselian trait. SGA 7 XIII (1.4.2)–(1.4.2.2) describes the vanishing complex
as the cone of specialization. The proof in this module follows the
decomposition recorded in the statement, not a particular text.
