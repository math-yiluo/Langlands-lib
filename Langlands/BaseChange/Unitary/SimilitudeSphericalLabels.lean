import Langlands.BaseChange.Unitary.SimilitudeLevelCharacter
import Langlands.BaseChange.Unitary.SimilitudeSeparationReduction
import Langlands.BaseChange.Unitary.SimilitudeLeviIwasawa
import Langlands.BaseChange.Unitary.SimilitudeJacquet
import Langlands.BaseChange.Unitary.SimilitudeSphericalSeparation

/-! # Weyl labels of the spherical constituent contain the absolute stabilizer

See `SimilitudeSphericalLabels.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {n : ℕ}
  [NeZero n] (C : SimilitudeModel S n)

/-- In the similitude group, the Weyl labels of a spherical constituent of an antidominant
principal series that is a subrepresentation contain the absolute stabilizer of the inducing
character, provided the unitary principal series of the standard Levi subgroups are
irreducible. -/
theorem sphericalLabelsContainAbsoluteStabilizer (h2 : IsUnit (2 : S))
    (hunit : ∀ P, (C.standardLeviPrincipalSeriesBorel P).UnitaryPrincipalSeriesIrreducible)
    (Tc : PrincipalSeries.TorusCoordinates C.principalSeriesBorel)
    (R : PrincipalSeries.RootData Tc) (hR : C.HasMatrixRootData Tc R (MonoidHom.id C.T) none) :
    C.principalSeriesBorel.SphericalLabelsContainAbsoluteStabilizer R := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  intro χ hχ V hV hsub
  have hR' : C.HasMatrixRootData Tc R (C.fullMatrixChart h2).incl none := hR
  obtain ⟨P', hP'⟩ : ∃ P', P' = StandardLeviShape.levelShape none
      ((C.fullMatrixChart h2).lambda Tc χ)
      ((C.fullMatrixChart h2).isLevelParameter_lambda Tc R hR' χ hχ) := ⟨_, rfl⟩
  have hrange : χ.absoluteStabilizer ⊆ Set.range
      (C.principalSeriesBorel.restrictEmbedding (C.standardLevi P') (C.isClosed_standardLevi P')
        (C.torus_le_standardLevi P')).weylMap := by
    subst hP'
    exact C.absoluteStabilizer_subset_range_weylMap h2 Tc R hR' χ hχ
  let e := C.principalSeriesBorel.restrictEmbedding (C.standardLevi P')
    (C.isClosed_standardLevi P') (C.torus_le_standardLevi P')
  have hJ := C.principalSeriesBorel_jacquetStatement h2
  have hJL := C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 P'
  have : Finite C.principalSeriesBorel.W :=
    C.principalSeriesBorel.finite_W_of_jacquetStatement hJ χ
  let _ : Fintype (C.principalSeriesBorel.restrict (C.standardLevi P') (C.isClosed_standardLevi P')
      (C.torus_le_standardLevi P')).W :=
    @Fintype.ofFinite _ ((C.standardLeviPrincipalSeriesBorel P').finite_W_of_jacquetStatement hJL
      (e.character χ))
  exact e.exists_sphericalLabels (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
    (fun g => C.exists_mul_mem_B g) (C.standardLevi_unipotentDecomposition P')
    (C.standardLevi_halfModulusRatio_torusAction P' h2) χ (hJ χ) (hJL _)
    (C.levelShape_principalSeries_isIrreducible h2 Tc R hR' χ hχ hP' (hunit P')) hrange V hV hsub

/-- In a standard Levi subgroup of the similitude group, the Weyl labels of a spherical
constituent of an antidominant principal series that is a subrepresentation contain the absolute
stabilizer of the inducing character, provided the unitary principal series of the standard Levi
subgroups are irreducible. -/
theorem standardLevi_sphericalLabelsContainAbsoluteStabilizer (h2 : IsUnit (2 : S))
    (hunit : ∀ P, (C.standardLeviPrincipalSeriesBorel P).UnitaryPrincipalSeriesIrreducible)
    (Q : StandardLeviShape C.unitary)
    (Tc : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel Q))
    (R : PrincipalSeries.RootData Tc)
    (hR : C.HasMatrixRootData Tc R (C.standardLeviTorusInclusion Q) (some Q)) :
    (C.standardLeviPrincipalSeriesBorel Q).SphericalLabelsContainAbsoluteStabilizer R := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  intro χ hχ V hV hsub
  have hR' : C.HasMatrixRootData Tc R (C.leviMatrixChart h2 Q).incl (some Q) := hR
  obtain ⟨P', hP'⟩ : ∃ P', P' = StandardLeviShape.levelShape (some Q)
      ((C.leviMatrixChart h2 Q).lambda Tc χ)
      ((C.leviMatrixChart h2 Q).isLevelParameter_lambda Tc R hR' χ hχ) := ⟨_, rfl⟩
  have hle : C.standardLevi P' ≤ C.standardLevi Q := by
    subst hP'
    exact C.standardLevi_levelShape_le Q _
  let e := C.standardLeviEmbedding hle
  have hJ := C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 Q
  have hJL := C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 P'
  have : Finite (C.standardLeviPrincipalSeriesBorel Q).W :=
    (C.standardLeviPrincipalSeriesBorel Q).finite_W_of_jacquetStatement hJ χ
  let _ : Fintype (C.standardLeviPrincipalSeriesBorel P').W :=
    @Fintype.ofFinite _ ((C.standardLeviPrincipalSeriesBorel P').finite_W_of_jacquetStatement hJL
      (e.character χ))
  exact e.exists_sphericalLabels
    (C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 Q)
    (fun l => by
      obtain ⟨k, hk, hkL, hb⟩ := C.exists_mul_mem_B_of_mem_standardLevi Q l.property
      exact ⟨⟨k, hkL⟩, hk, hb⟩)
    (C.standardLeviEmbedding_unipotentDecomposition hle)
    (C.standardLeviEmbedding_halfModulusRatio_torusAction h2 hle) χ (hJ χ) (hJL _)
    (C.standardLevi_levelShape_principalSeries_isIrreducible h2 Q Tc R hR' χ hχ hP' hle
      (hunit P'))
    (C.standardLevi_absoluteStabilizer_subset_range_weylMap h2 Q Tc R hR' χ hχ hP' hle) V hV hsub

/-- Spherical weight separation in the similitude group and in its standard Levi subgroups
follows from the description of the spherical constituent and the irreducibility of the unitary
principal series of the standard Levi subgroups. -/
theorem sphericalWeightSeparation_of_sphericalSubrepresentation (h2 : IsUnit (2 : S)) {q : ℕ}
    (hunit : ∀ P, (C.standardLeviPrincipalSeriesBorel P).UnitaryPrincipalSeriesIrreducible)
    (hsub : C.SphericalSubrepresentation q) : C.SphericalWeightSeparation q := by
  refine ⟨⟨hsub.1.1, fun T R hq hR => ?_⟩, fun P => ⟨(hsub.2 P).1, fun T R hq hR => ?_⟩⟩
  · exact C.principalSeriesBorel.sphericalWeightSeparation_of R
      (C.principalSeriesBorel_jacquetStatement h2)
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2) (hsub.1.2 T R hq hR)
      (C.sphericalLabelsContainAbsoluteStabilizer h2 hunit T R hR)
  · exact (C.standardLeviPrincipalSeriesBorel P).sphericalWeightSeparation_of R
      (C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 P)
      (C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P) ((hsub.2 P).2 T R hq hR)
      (C.standardLevi_sphericalLabelsContainAbsoluteStabilizer h2 hunit P T R hR)

end SimilitudeModel

section LocalField

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- Two is invertible in the multiplier algebra of an unramified étale extension of a field of
characteristic zero. -/
theorem UnramifiedEtaleCoordinates.isUnit_two (E : UnramifiedEtaleCoordinates F) :
    IsUnit (2 : E.L) := by
  have h := (IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F E.L)
  rwa [map_ofNat] at h

/-- Labesse's separation of the spherical constituent for the base and upper similitude groups
and their standard Levi subgroups follows from the description of the spherical constituent and
the irreducibility of the unitary principal series. -/
theorem unramifiedSimilitudeSphericalWeightSeparation_of (D : UnramifiedSimilitudeDatum F n)
    (hsub : UnramifiedSimilitudeSphericalSubrepresentation D)
    (hunit : UnramifiedSimilitudeUnitaryPrincipalSeriesIrreducible D) :
    UnramifiedSimilitudeSphericalWeightSeparation D :=
  ⟨D.base.sphericalWeightSeparation_of_sphericalSubrepresentation
      (IsUnit.mk0 (2 : F) two_ne_zero) hunit.2.2.1 hsub.1,
    D.upper.sphericalWeightSeparation_of_sphericalSubrepresentation
      D.extension.isUnit_two hunit.2.2.2 hsub.2⟩

end LocalField

end Langlands.BaseChange.Unitary
