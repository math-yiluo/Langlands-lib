import Langlands.BaseChange.Unitary.PrincipalSeriesChamberImages
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviSemisimple
import Langlands.BaseChange.Unitary.SimilitudeSphericalCFunctionProof

/-! # The spherical constituent in the two weak chambers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries Langlands.Group.RelativeWeyl

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

theorem hasLevelImages_full (h2 : IsUnit (2 : S))
    {T : TorusCoordinates C.principalSeriesBorel} {R : RootData T}
    (hR : C.HasMatrixRootData T R (C.fullMatrixChart h2).incl none) :
    (C.fullMatrixChart h2).HasLevelImages hR (C.principalSeriesBorel_isIwasawa h2) := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  intro a ha d η hη hd j hj
  let P := (C.fullMatrixChart h2).targetShape hR a ha
  let e := C.principalSeriesBorel.restrictEmbedding (C.standardLevi P) (C.isClosed_standardLevi P)
    (C.torus_le_standardLevi P)
  have hi := C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P
  have hs := C.levelShape_principalSeries_semisimple h2 T R hR a ha (P' := P) rfl
    (C.standardLevi_unitarySemisimple h2 P)
  have hL := hasSphericalSummand_of_semisimple (C.standardLeviPrincipalSeriesBorel P).level.openSubgroup
    (C.standardLeviPrincipalSeriesBorel P).level.isCompact
    (hi.finrank_fixedVectors_principalSeries (e.character a)) hs
  refine BorelData.BorelEmbedding.hasSphericalImage_of_detectsQuotients (e := e)
    (C.standardLevi_unipotentDecomposition P) a (C.principalSeriesBorel_isIwasawa h2) hi
    (fun _ hx => hx) (C.standardLevi_halfModulusRatio_torusAction P h2)
    (C.principalSeriesBorel_jacquetStatement h2) (C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 P)
    hL η ?_ d hd j hj
  intro y hy
  have hm := hη y hy
  rw [← QuotientGroup.out_eq' y]
  exact e.mk_mem_range_weylMap Subtype.val_injective _ (l := ⟨_,hm⟩) rfl

theorem hasLevelImages_levi (h2 : IsUnit (2 : S)) (Q : StandardLeviShape C.unitary)
    {T : TorusCoordinates (C.standardLeviPrincipalSeriesBorel Q)} {R : RootData T}
    (hR : C.HasMatrixRootData T R (C.leviMatrixChart h2 Q).incl (some Q)) :
    (C.leviMatrixChart h2 Q).HasLevelImages hR (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 Q) := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  intro a ha d η hη hd j hj
  let P := (C.leviMatrixChart h2 Q).targetShape hR a ha
  have hle : C.standardLevi P ≤ C.standardLevi Q := C.standardLevi_levelShape_le Q
    ((C.leviMatrixChart h2 Q).isLevelParameter_lambda T R hR a ha)
  let e := C.standardLeviEmbedding hle
  have hi := C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P
  have hs := C.standardLevi_levelShape_principalSeries_semisimple h2 Q T R hR a ha rfl hle
    (C.standardLevi_unitarySemisimple h2 P)
  have hL := hasSphericalSummand_of_semisimple (C.standardLeviPrincipalSeriesBorel P).level.openSubgroup
    (C.standardLeviPrincipalSeriesBorel P).level.isCompact
    (hi.finrank_fixedVectors_principalSeries (e.character a)) hs
  refine BorelData.BorelEmbedding.hasSphericalImage_of_detectsQuotients (e := e)
    (C.standardLeviEmbedding_unipotentDecomposition hle) a
    (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 Q) hi
    (fun _ hx => hx) (C.standardLeviEmbedding_halfModulusRatio_torusAction h2 hle)
    (C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 Q)
    (C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 P) hL η ?_ d hd j hj
  intro y hy
  have hm := hη y hy
  rw [← QuotientGroup.out_eq' y]
  exact e.mk_mem_range_weylMap (Subgroup.inclusion_injective hle) _ (l := ⟨_,hm⟩) rfl

theorem sphericalSubrepresentation_of_cFunction (h2 : IsUnit (2 : S)) {q : ℕ}
    (hc : C.SphericalCFunction q) : C.SphericalSubrepresentation q := by
  have : SecondCountableTopology C.G := C.secondCountableTopology
  refine ⟨⟨hc.1.1, ?_⟩, fun P => ⟨(hc.2 P).1, ?_⟩⟩
  · intro T R hq hR
    have := C.compactSpace_leftQuotient_B
    exact (C.fullMatrixChart h2).sphericalSubrepresentationStatement hR
      (C.principalSeriesBorel_isIwasawa h2) (hc.1.2 T R hq hR)
      (C.hasLevelImages_full h2 hR) (C.hasBlockPermutations_full h2)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
      C.isClosedEmbedding_toPi.isEmbedding C.mem_oppositeRadical_iff
      C.inverseTransposeContinuousAut (fun g w => congrFun (C.toPi_inverseTransposeFun g) w)
      (fun x _ u hu a b ha ha' hb hb' hab =>
        (C.exists_toPi_eq_of_factorization x u hu a b ha ha' hb hb' hab).imp fun _ hg => hg.1)
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
      (C.continuous_principalSeriesBorel_projection h2) (C.hasStrictLevel h2 hR)
  · intro T R hq hR
    have := C.compactSpace_leftQuotient_standardLevi P
    have : SecondCountableTopology (C.standardLevi P) := TopologicalSpace.Subtype.secondCountableTopology _
    refine (C.leviMatrixChart h2 P).sphericalSubrepresentationStatement hR
      (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P) ((hc.2 P).2 T R hq hR)
      (C.hasLevelImages_levi h2 P hR) (C.hasBlockPermutations_levi h2 P) ?_ ?_
      (C.isClosedEmbedding_toPi_comp_standardLevi P).isEmbedding
      (fun g => C.mem_oppositeRadical_iff g.val) (C.standardLeviInverseTranspose P)
      (fun g w => congrFun (C.toPi_inverseTransposeFun g.val) w)
      (fun x _ u hu a b ha ha' hb hb' hab => by
        obtain ⟨g, hgL, hg⟩ := C.exists_toPi_eq_of_factorization_standardLevi P x.val u.val x.2
          hu u.2 a b ha ha' hb hb' hab
        exact ⟨⟨g, hgL⟩, hg⟩)
      (C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P)
      (C.continuous_standardLeviPrincipalSeriesBorel_projection h2 P) (C.hasStrictLevel_standardLevi h2 P hR)
    · intro x Q hQ
      cases hQ
      exact C.standardLevi_weylPerm_preserves_blocks h2 P x
    · intro Q hQ g
      cases hQ
      exact g.property

end SimilitudeModel

/-- The fixed line, unique spherical constituent and both weak chamber descriptions over
the base and the unramified extension, including every standard Levi subgroup. -/
theorem unramifiedSimilitudeSphericalSubrepresentation {F : Type*} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (D : UnramifiedSimilitudeDatum F n) : UnramifiedSimilitudeSphericalSubrepresentation D := by
  have h2 : IsUnit (2 : F) := (two_ne_zero (α := F)).isUnit
  have h2L : IsUnit (2 : D.extension.L) := by
    have h := h2.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  obtain ⟨hb,hu⟩ := unramifiedSimilitudeSphericalCFunction D
  exact ⟨D.base.sphericalSubrepresentation_of_cFunction h2 hb,
    D.upper.sphericalSubrepresentation_of_cFunction h2L hu⟩

end Langlands.BaseChange.Unitary
