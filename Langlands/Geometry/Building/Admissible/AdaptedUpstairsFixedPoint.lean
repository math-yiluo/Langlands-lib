import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.Admissible.StabilizerTorusProof
import Langlands.Geometry.Building.GenericVertexApartmentRigidity
import Langlands.Geometry.Building.IntegerValuationBoundedBuildingOrbits
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.IntegerValuationOneStabilizerBounded
import Langlands.Geometry.Building.IntegerValuationRetractionDistance

/-! # The upstairs fixed point for adaptedness -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k]
    {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private instance ambientAffine (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom J.X.hom] : IsAffine J.X.left :=
  isAffine_of_isAffineHom J.X.hom

/-- A surjective integer valuation has a unit of order one. -/
theorem exists_order_one_of_surjective (hv : Function.Surjective v) :
    ∃ t : kˣ, IntegerValuation.order v t = 1 := by
  obtain ⟨a, ha⟩ := hv (WithZero.exp (-1 : ℤ))
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  refine ⟨Units.mk0 a ha0, ?_⟩
  simp [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, ha]

/-- Common apartments and chamber retractions give the complete invariant root metric. -/
theorem exists_completeRootDistanceMetric (B : IntegerValuationBuildingData v G)
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1) :
    ∃ m : MetricSpace B.ReducedBuilding,
      letI := m
      CompleteSpace B.ReducedBuilding ∧ Langlands.Geometry.Metric.KP.IsNonpositivelyCurved
        B.ReducedBuilding ∧ IsIsometricSMul (rationalPoints G) B.ReducedBuilding ∧
        B.apartment.IsRootDistanceMetric m := by
  obtain ⟨d, hsmul, hapt, hret⟩ := B.exists_retractionDistance hunit
  obtain ⟨m, hm, hcomplete, hNPC, hiso⟩ :=
    exists_metric_of_retractionDistance (B.hasCommonApartments hunit) hsmul hapt hret
  refine ⟨m, hcomplete, hNPC, hiso, fun g a b => ?_⟩
  exact (hm _ _).trans ((hsmul g _ _).trans (hapt a b))

variable [ValuativeRel k] [v.Compatible]

/-- In the invariant root metric, the image of the source norm-one stabilizer
fixes a target point. Character restriction preserves the norm-one condition. -/
theorem exists_enlargedStabilizer_le_comap_of_bounded
    (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)
    (f : G ⟶ H) [MetricSpace B'.ReducedBuilding] [CompleteSpace B'.ReducedBuilding]
    [IsIsometricSMul (rationalPoints H) B'.ReducedBuilding]
    (hNPC : Langlands.Geometry.Metric.KP.IsNonpositivelyCurved B'.ReducedBuilding)
    (hcommon : B'.apartment.HasCommonApartments)
    (x : B.ReducedBuilding) (a : B'.Apartment)
    (hx : IsAlgebraicallyBounded k G.X (B.oneStabilizer x : Set (rationalPoints G)))
    (ha : IsAlgebraicallyBounded k H.X (B'.sharpFixer {a} : Set (rationalPoints H))) :
    ∃ y : B'.ReducedBuilding,
      B.enlargedStabilizer (x, 0) ≤
        (B'.enlargedStabilizer (y, 0)).comap (rationalPoints.map f) := by
  let P := (B.oneStabilizer x).map (rationalPoints.map f)
  have hP : IsAlgebraicallyBounded k H.X (P : Set (rationalPoints H)) :=
    hx.image_rationalPointsMap f
  obtain ⟨y, hy⟩ := B'.exists_fixed_of_commonApartments hNPC hcommon a ha P hP
  refine ⟨y, ?_⟩
  rw [enlargedStabilizer_eq_oneStabilizer, enlargedStabilizer_eq_oneStabilizer]
  intro g hg
  have hg' := B.mem_oneStabilizer.mp hg
  exact B'.mem_oneStabilizer.mpr
    ⟨IntegerValuation.map_mem_characterValuationKernel v f hg'.1,
      hy _ (Subgroup.mem_map_of_mem (rationalPoints.map f) hg)⟩

end Langlands.Geometry.Building.IntegerValuationBuildingData
