import Langlands.Geometry.Building.TameDescent.FiniteGroupChartAction
import Langlands.Geometry.Building.UnramifiedUnitFixedSplitApartment
import Langlands.Geometry.Metric.KPBoundedSetStabilizerProof
import Langlands.Geometry.Metric.KPCompleteNPCGeodesicProof

/-! # A common fixed point for the finite action and the split torus units -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
variable [IsAffineHom H.X.hom] (B : BuildingData F H)
variable {Θ : Type u} [Group Θ] [Finite Θ]

/-- In the presence of a finite chart action, a split torus in the fixed
group has a chart containing a common fixed point of the action and its units. -/
def ThetaCommonFixedPointStatement [Finite Θ] : Prop :=
  ∀ (θ : Θ →* Aut H) (ρ : Θ →* Equiv.Perm B.ReducedBuilding),
    IsThetaBuildingAction F θ B ρ →
    ∀ (C : GroupScheme (Spec (CommRingCat.of K))) (c : C ⟶ H),
      IsFixedPointRepresentation θ c →
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of K))) (i : S.toGrp ⟶ C),
        IsSplitSubtorus (i ≫ c) →
        ∃ (g : rationalPoints H) (f : S ⟶ B.S) (x : B.Apartment),
          CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i ≫ c ∧
          ∀ t : Θ, ρ t (B.translatedApartmentMap g x) = B.translatedApartmentMap g x

set_option maxHeartbeats 1700000 in
/-- The orbit of a unit-fixed point is still unit-fixed and is a finite
invariant set. Its closed convex hull has a common isometric fixed point. -/
theorem thetaCommonFixedPoint : ThetaCommonFixedPointStatement B (Θ := Θ) := by
  intro θ ρ hρ C c hc S i hi
  obtain ⟨g, f, hf⟩ := exists_translatedApartment_torusFactor B (i ≫ c) hi
  let x := Classical.arbitrary B.Apartment
  let y := B.translatedApartmentMap g x
  have hy (s : rationalPoints S.toGrp) (hs : s ∈ characterValuationKernel (valuation F) S.toGrp) :
      rationalPoints.map (i ≫ c) s • y = y :=
    unit_smul_translatedApartmentMap B hf hs x
  obtain ⟨d, hsmul, hapt, hret⟩ := retractionDistance F H B
  obtain ⟨m, hm, hcomplete, hnpc, hiso⟩ :=
    IntegerValuationBuildingData.exists_metric_of_retractionDistance (commonApartments F H B)
      hsmul hapt hret
  let : MetricSpace B.ReducedBuilding := m
  let : CompleteSpace B.ReducedBuilding := hcomplete
  let : IsIsometricSMul (rationalPoints H) B.ReducedBuilding := hiso
  have hapt' (a b : B.Apartment) :
      dist (B.apartmentMap a) (B.apartmentMap b) = B.apartment.rootDistance a b :=
    (hm _ _).trans (hapt a b)
  let M := Set.range fun t : Θ => ρ t y
  have hMne : M.Nonempty := ⟨ρ 1 y, ⟨1, rfl⟩⟩
  have hMb : Bornology.IsBounded M := (Set.finite_range _).isBounded
  obtain ⟨z, hz⟩ := boundedSetStabilizerFixedPoint B.ReducedBuilding hnpc
    (completeNPCGeodesic B.ReducedBuilding hnpc) M hMne hMb
  have hzθ (t : Θ) : ρ t z = z := by
    let e : B.ReducedBuilding ≃ᵢ B.ReducedBuilding := ⟨ρ t, hρ.isometry hapt' t⟩
    apply hz e
    change (fun u => ρ t u) '' M = M
    ext u
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨t * s, by change ρ (t * s) y = ρ t (ρ s y); rw [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨s, rfl⟩
      refine ⟨ρ (t⁻¹ * s) y, ⟨t⁻¹ * s, rfl⟩, ?_⟩
      change ρ t (ρ (t⁻¹ * s) y) = ρ s y
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
  have hzu (s : rationalPoints S.toGrp) (hs : s ∈ characterValuationKernel (valuation F) S.toGrp) :
      rationalPoints.map (i ≫ c) s • z = z := by
    let e : B.ReducedBuilding ≃ᵢ B.ReducedBuilding :=
      IsometryEquiv.constSMul (rationalPoints.map (i ≫ c) s)
    have hM (w : B.ReducedBuilding) (hw : w ∈ M) : e w = w := by
      obtain ⟨t, rfl⟩ := hw
      change rationalPoints.map (i ≫ c) s • ρ t y = ρ t y
      rw [← hρ.map_smul_of_fixedPointRepresentation hc i, hy s hs]
    apply hz e
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      rwa [hM w' hw']
    · exact fun hw => ⟨w, hw, hM w hw⟩
  obtain ⟨h, f', a, _, hh, ha, _⟩ :=
    exists_translatedApartment_of_unitFixed_pair B (i ≫ c) hi z z hzu hzu
  exact ⟨h, f', a, hh, fun t => by rw [ha]; exact hzθ t⟩

end Langlands.Geometry.Building.MaximalUnramified
