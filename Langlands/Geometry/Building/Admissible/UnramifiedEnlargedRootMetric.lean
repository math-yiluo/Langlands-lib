import Langlands.Geometry.Building.Admissible.UnramifiedEmbeddingMetricStatement
import Langlands.Geometry.Building.IntegerValuationRetractionDistance
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # The enlarged root metric over the maximal unramified field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ENNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable
open Langlands.Geometry.Building.IntegerValuationBuildingData Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (C : MaximalUnramified.BuildingData F H) [MetricSpace C.EnlargedBuilding]

/-- Every enlarged root metric is complete and satisfies the NPC midpoint inequality. -/
theorem completeSpace_and_npc_of_isEnlargedRootMetric (hC : C.IsEnlargedRootMetric) :
    CompleteSpace C.EnlargedBuilding ∧ IsNonpositivelyCurved C.EnlargedBuilding := by
  obtain ⟨n, coord, hcoord⟩ := hC
  obtain ⟨d, hsmul, hapt, hret⟩ := C.exists_retractionDistance
    (MaximalUnramified.exists_order_eq_one F)
  obtain ⟨m, hdist, hcomplete, hnpc, _⟩ :=
    exists_metric_of_retractionDistance (MaximalUnramified.commonApartments F H C)
      hsmul hapt hret
  let _ := m
  let : CompleteSpace C.ReducedBuilding := hcomplete
  have hd : d = C.invariantRootDistance := C.eq_invariantRootDistance_of_invariant d hsmul hapt
  have hroot (x y : C.EnlargedBuilding) : dist x y =
      Real.sqrt (dist x.1 y.1 ^ 2 + dist (coord x.2) (coord y.2) ^ 2) := by
    rw [hcoord, hdist, hd]
  constructor
  · let e : C.EnlargedBuilding ≃ WithLp 2 (C.ReducedBuilding × EuclideanSpace ℝ (Fin n)) :=
      (Equiv.prodCongr (Equiv.refl _) coord.toEquiv).trans (WithLp.equiv 2 _).symm
    have he : Isometry e := Isometry.of_dist_eq fun x y => by
      rw [hroot, WithLp.prod_dist_eq_add (p := 2) (by norm_num), Real.sqrt_eq_rpow]
      have htwo : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      simp only [htwo, Real.rpow_natCast]
      all_goals rfl
    exact (show C.EnlargedBuilding ≃ᵢ _ from ⟨e, he⟩).completeSpace
  · have hsq (x y : C.EnlargedBuilding) : dist x y ^ 2 =
        dist x.1 y.1 ^ 2 + dist (coord x.2) (coord y.2) ^ 2 := by
      rw [hroot, Real.sq_sqrt (by positivity)]
    intro x y
    obtain ⟨p, hp⟩ := hnpc x.1 y.1
    obtain ⟨q, hq⟩ := isNonpositivelyCurved_of_innerProductSpace (coord x.2) (coord y.2)
    refine ⟨(p, coord.symm q), fun z => ?_⟩
    simp only [hsq, LinearEquiv.apply_symm_apply]
    linarith [hp z.1, hq (coord z.2)]

/-- The rational-point action preserves the enlarged root metric. -/
theorem isometry_smul_of_isEnlargedRootMetric (hC : C.IsEnlargedRootMetric)
    (g : rationalPoints H) : Isometry (fun x : C.EnlargedBuilding => g • x) := by
  obtain ⟨n, coord, hcoord⟩ := hC
  refine Isometry.of_dist_eq fun x y => ?_
  rw [hcoord, hcoord]
  change Real.sqrt (C.invariantRootDistance (g • x.1) (g • y.1) ^ 2 +
    dist (coord (x.2 - (valuationHom (MaximalUnramified.valuation F) H g).toAdd))
      (coord (y.2 - (valuationHom (MaximalUnramified.valuation F) H g).toAdd)) ^ 2) = _
  rw [C.invariantRootDistance_smul, map_sub, map_sub, dist_sub_right]

section Apartments

attribute [local instance] rootDistanceFintype rootMetricSpace rootNormedAddTorsor

local instance : NormedAddCommGroup (TranslationSpace C.i) :=
  RootTranslationMetric.normedAddCommGroup C.i

local instance : NormedSpace ℝ (TranslationSpace C.i) :=
  RootTranslationMetric.normedSpace C.i

private theorem dist_chart {n : ℕ}
    (coord : EnlargedCentral (MaximalUnramified.valuation F) H ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hcoord : ∀ x y : C.EnlargedBuilding, dist x y =
      Real.sqrt (C.invariantRootDistance x.1 y.1 ^ 2 + dist (coord x.2) (coord y.2) ^ 2))
    (g : rationalPoints H) (a b : C.EnlargedApartment) :
    dist (C.enlargedTranslatedApartmentMap g a) (C.enlargedTranslatedApartmentMap g b) =
      Real.sqrt (dist a.1 b.1 ^ 2 + dist (coord a.2) (coord b.2) ^ 2) := by
  rw [hcoord]
  change Real.sqrt (C.invariantRootDistance (g • C.apartmentMap a.1) (g • C.apartmentMap b.1) ^ 2 +
    dist (coord (a.2 - (valuationHom (MaximalUnramified.valuation F) H g).toAdd))
      (coord (b.2 - (valuationHom (MaximalUnramified.valuation F) H g).toAdd)) ^ 2) = _
  rw [map_sub, map_sub, dist_sub_right, C.invariantRootDistance_smul_apartmentMap]
  change Real.sqrt (C.apartment.rootDistance a.1 b.1 ^ 2 +
    dist (coord a.2) (coord b.2) ^ 2) = _
  rw [rootDistance_eq_dist C]

/-- Simultaneous translation of two points in one enlarged apartment preserves distance. -/
theorem dist_enlargedChart_vadd (hC : C.IsEnlargedRootMetric) (g : rationalPoints H)
    (w : TranslationSpace C.i × EnlargedCentral (MaximalUnramified.valuation F) H)
    (a b : C.EnlargedApartment) :
    dist (C.enlargedTranslatedApartmentMap g (w +ᵥ a))
        (C.enlargedTranslatedApartmentMap g (w +ᵥ b)) =
      dist (C.enlargedTranslatedApartmentMap g a) (C.enlargedTranslatedApartmentMap g b) := by
  obtain ⟨n, coord, hcoord⟩ := hC
  rw [dist_chart C coord hcoord, dist_chart C coord hcoord]
  change Real.sqrt (dist (w.1 +ᵥ a.1) (w.1 +ᵥ b.1) ^ 2 +
    dist (coord (w.2 + a.2)) (coord (w.2 + b.2)) ^ 2) = _
  rw [dist_vadd_cancel_left, map_add, map_add, dist_add_left]

/-- The image of an affine segment has the normalized constant-speed distance law. -/
theorem dist_enlargedChart_lineMap (hC : C.IsEnlargedRootMetric) (g : rationalPoints H)
    (a b : C.EnlargedApartment) (s t : ℝ) :
    dist (C.enlargedTranslatedApartmentMap g (AffineMap.lineMap a b s))
        (C.enlargedTranslatedApartmentMap g (AffineMap.lineMap a b t)) =
      dist s t * dist (C.enlargedTranslatedApartmentMap g a) (C.enlargedTranslatedApartmentMap g b) := by
  obtain ⟨n, coord, hcoord⟩ := hC
  have hline (r : ℝ) : coord (AffineMap.lineMap a.2 b.2 r) =
      AffineMap.lineMap (coord a.2) (coord b.2) r :=
    coord.toLinearMap.toAffineMap.apply_lineMap a.2 b.2 r
  rw [dist_chart C coord hcoord, dist_chart C coord hcoord,
    AffineMap.fst_lineMap, AffineMap.fst_lineMap, AffineMap.snd_lineMap, AffineMap.snd_lineMap,
    hline, hline, dist_lineMap_lineMap, dist_lineMap_lineMap,
    mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq dist_nonneg]

end Apartments

/-- Affine segments with matching endpoint images in two charts have matching images. -/
theorem enlargedChart_lineMap_eq (hC : C.IsEnlargedRootMetric)
    (hnpc : IsNonpositivelyCurved C.EnlargedBuilding)
    {g h : rationalPoints H} {a b a' b' : C.EnlargedApartment}
    (ha : C.enlargedTranslatedApartmentMap g a = C.enlargedTranslatedApartmentMap h a')
    (hb : C.enlargedTranslatedApartmentMap g b = C.enlargedTranslatedApartmentMap h b')
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    C.enlargedTranslatedApartmentMap g (AffineMap.lineMap a b t) =
      C.enlargedTranslatedApartmentMap h (AffineMap.lineMap a' b' t) := by
  have hleft (k : rationalPoints H) (p q : C.EnlargedApartment) :
      dist (C.enlargedTranslatedApartmentMap k p)
          (C.enlargedTranslatedApartmentMap k (AffineMap.lineMap p q t)) =
        t * dist (C.enlargedTranslatedApartmentMap k p) (C.enlargedTranslatedApartmentMap k q) := by
    simpa only [AffineMap.lineMap_apply_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht₀]
      using C.dist_enlargedChart_lineMap hC k p q 0 t
  have hright (k : rationalPoints H) (p q : C.EnlargedApartment) :
      dist (C.enlargedTranslatedApartmentMap k (AffineMap.lineMap p q t))
          (C.enlargedTranslatedApartmentMap k q) =
        (1 - t) * dist (C.enlargedTranslatedApartmentMap k p) (C.enlargedTranslatedApartmentMap k q) := by
    simpa only [AffineMap.lineMap_apply_one, Real.dist_eq, abs_sub_comm t 1,
      abs_of_nonneg (sub_nonneg.mpr ht₁)] using C.dist_enlargedChart_lineMap hC k p q t 1
  apply eq_of_dist_eq_of_dist_add_eq hnpc
    (x := C.enlargedTranslatedApartmentMap g a) (y := C.enlargedTranslatedApartmentMap g b)
  · rw [hleft, ha, hleft, hb]
  · rw [hright, hb, hright, ha]
  · rw [hleft, hright]
    ring

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
