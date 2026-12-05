import Langlands.Correspondence.Laumon.TraitSpecializationLocalization
import Langlands.Correspondence.Laumon.TraitClosedPullbackSpecialization
import Langlands.Correspondence.Laumon.TraitGenericFibreAction
import Langlands.Correspondence.Laumon.TraitLowerShriekVanishing

/-!
# The arithmetic specialization triangle on the origin trait

This module proves `TraitSpecializationTriangleStatement`. Let `k` be a finite field, `ℓ` a prime
different from its characteristic, and `Λ = ℚ̄_ℓ` (`Profinite.padicAlgClRingObj ℓ`). On the
henselian end trait `T` with origin `FourierEnd.zero` over `k`, with structural map `b`, rational
closed point `i` and generic open immersion `j`, the vanishing-cycles system is the system of
functorial cones of specialization on the identity chart, `chartConeMaps (ι := endStrictRingHom k)
(𝟙 T)`. The proof assembles the following results.

* The system is a vanishing-cycles system: `chartConeMaps_isSystem`.
* The geometric generic fibre comparison of every complex on the generic point is invertible and
  Galois equivariant: `isTraitGenericFibreComparison`.
* The restriction `Rb_* K ⟶ Li^* K` is invertible for every `K`:
  `isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing` applied to
  `traitLowerShriekSectionsVanishing`.
* The extension-by-zero map to the cone of specialization is invertible because `i` and `j` have
  complementary images (`isCompl_endClosedPoint_puncturedEndToTrait`):
  `isIso_traitSpecializationExtension_of_isCompl`.
* For a bounded constructible `K`, the six properties of the triangle are
  `traitSpecializationTriangle_distinguished`, `leftDerivedUpperStar_map_traitSpecializationMap`,
  `boundedConstructible_traitSpecializationGenericCone`,
  `isIso_nearbySpecialization_traitClosedPullback`,
  `isIso_chartConeMaps_map_traitSpecializationQuotient` and
  `isIso_chartVanishingTriangle_mor₂_openImmersionLowerShriek`.
* Naturality: `isTraitSpecializationNatural`.
-/

universe u

open CategoryTheory

namespace Langlands.Henniart.Laumon

/-- **The arithmetic specialization triangle on the origin trait** (Fu 2014, Lemma 4.1 and its
proof, printed pp. 112–113; the vanishing complex as the cone of specialization is SGA 7 XIII
(1.4.2)–(1.4.2.2)). For a bounded constructible `ℚ̄_ℓ`-complex `K` on the
henselian origin trait over a finite field, the restriction `Rb_* K ⟶ Li^* K` and the
extension-by-zero map to the cone of specialization are invertible, and the resulting triangle
`Lb^* Li^* K ⟶ K ⟶ Dj_! C ⟶` has the properties of `IsTraitSpecializationTriangle` for the
system of functorial cones of specialization on the identity chart. The triangle is natural in
`K`, and the geometric generic fibre comparison is an equivariant isomorphism. -/
theorem traitSpecializationTriangleExists : TraitSpecializationTriangleStatement.{u} := by
  intro k _ _ ℓ _ _
  have hres := isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing
    (Profinite.padicAlgClRingObj.{u} ℓ)
    (traitLowerShriekSectionsVanishing (k := k) (Profinite.padicAlgClRingObj.{u} ℓ))
  have hc := isCompl_endClosedPoint_puncturedEndToTrait k FourierEnd.zero
  refine ⟨chartConeMaps (ι := endStrictRingHom k) (𝟙 _), chartConeMaps_isSystem _,
    fun D _ ↦ isTraitGenericFibreComparison _ D, fun K hK ↦ ?_,
    fun K K' g h h' h₀ h₀' ↦ isTraitSpecializationNatural _ K K' g h h' h₀ h₀'⟩
  have h := hres K
  have h₀ := isIso_traitSpecializationExtension_of_isCompl _ hc K h
  exact ⟨h, h₀, traitSpecializationTriangle_distinguished _ K h h₀,
    leftDerivedUpperStar_map_traitSpecializationMap _ K h,
    boundedConstructible_traitSpecializationGenericCone ℓ K hK h,
    isIso_nearbySpecialization_traitClosedPullback ℓ K hK,
    isIso_chartConeMaps_map_traitSpecializationQuotient ℓ K hK h h₀,
    isIso_chartVanishingTriangle_mor₂_openImmersionLowerShriek _ _⟩

end Langlands.Henniart.Laumon
