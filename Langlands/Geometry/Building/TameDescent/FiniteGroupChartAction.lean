import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding
import Langlands.Geometry.Building.UnramifiedAffineRootDerivativesProof
import Langlands.Geometry.Building.UnramifiedRetractionDistanceProof
import Langlands.BruhatTits.SpecialCompact.LeviSpecialPoint

/-! # Equivariance and the metric of a finite group of building automorphisms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {BH : BuildingData F H} {Θ : Type u} [Group Θ]
  {θ : Θ →* Aut H} {ρ : Θ →* Equiv.Perm BH.ReducedBuilding}

namespace IsThetaBuildingAction

/-- The apartment chart formulas give equivariance at every building point. -/
theorem map_smul (hρ : IsThetaBuildingAction F θ BH ρ) (t : Θ)
    (g : rationalPoints H) (x : BH.ReducedBuilding) :
    ρ t (g • x) = rationalPoints.map (θ t).asIso.hom g • ρ t x := by
  obtain ⟨c, e, he⟩ := hρ t
  obtain ⟨k, a, rfl⟩ := BH.exists_smul_apartmentMap x
  rw [← mul_smul, he.map_smul_apartmentMap, he.map_smul_apartmentMap, map_mul, mul_smul,
    mul_smul, mul_smul]

/-- The image of any group factoring through the scheme of fixed points acts on the building
by transformations commuting with the given chart action. -/
theorem map_smul_of_fixedPointRepresentation (hρ : IsThetaBuildingAction F θ BH ρ)
    {C G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    {c : C ⟶ H} (hc : IsFixedPointRepresentation θ c) (j : G ⟶ C)
    (t : Θ) (g : rationalPoints G) (x : BH.ReducedBuilding) :
    ρ t (rationalPoints.map (j ≫ c) g • x) = rationalPoints.map (j ≫ c) g • ρ t x := by
  rw [hρ.map_smul]
  have hg := (hc.2 _ (rationalPoints.map (j ≫ c) g)).mp
    ⟨rationalPoints.map j g, by simp only [rationalPoints.map_apply, Grp.comp_hom_hom,
      Category.assoc]⟩ t
  exact congrArg (· • ρ t x) hg

/-- An affine self-equivalence preserving the affine roots preserves the Euclidean root distance.
Its dual linear map permutes the actual relative-root forms. -/
theorem rootDistance_eq_of_transportedRoots_eq (e : BH.Apartment ≃ᵃ[ℝ] BH.Apartment)
    (he : AffineRootSystem.transportedRoots e BH.affineRoots = BH.affineRoots)
    (x y : BH.Apartment) : BH.apartment.rootDistance (e x) (e y) =
      BH.apartment.rootDistance x y := by
  let R := AffineRootSystem.derivativeRoots BH.affineRoots
  have hR : R = Set.range (rootForm BH.i) := unramifiedAffineRootDerivatives F H BH
  let E : relativeRoots BH.i ≃ R :=
    (Equiv.ofInjective _ (Langlands.BruhatTits.SpecialCompact.rootForm_injective_of_split
      BH.isMaximalSplitTorus.isSplitSubtorus.1 BH.i)).trans (Set.equivOfEq hR.symm)
  let d := AffineRootSystem.derivativeTransport e
  have hd : d '' R = R := by
    change AffineRootSystem.derivativeTransport e '' R = R
    rw [← AffineRootSystem.derivativeRoots_transportedRoots, he]
  let D : R ≃ R := (d.toEquiv.image R).trans (Set.equivOfEq hd)
  let σ : relativeRoots BH.i ≃ relativeRoots BH.i := E.trans (D.trans E.symm)
  have hσ (α : relativeRoots BH.i) : rootForm BH.i (σ α) = d (rootForm BH.i α) := by
    change (E (E.symm (D (E α)))).val = _
    rw [E.apply_symm_apply]
    rfl
  have hv : e x -ᵥ e y = e.linear (x -ᵥ y) :=
    (e.toAffineMap.linear_apply_vsub x y).symm
  rw [KPApartmentData.rootDistance, KPApartmentData.rootDistance, hv]
  congr 1
  refine (finsum_comp_equiv σ (f := fun α => rootForm BH.i α (e.linear (x -ᵥ y)) ^ 2)).symm.trans
    (finsum_congr fun α => ?_)
  rw [hσ]
  change (rootForm BH.i α (e.linear.symm (e.linear (x -ᵥ y)))) ^ 2 = _
  rw [LinearEquiv.symm_apply_apply]

/-- Every chart automorphism is an isometry for a building metric that restricts to the
Euclidean root distance and is invariant under rational points. -/
theorem isometry (hρ : IsThetaBuildingAction F θ BH ρ) [MetricSpace BH.ReducedBuilding]
    [IsIsometricSMul (rationalPoints H) BH.ReducedBuilding]
    (hapt : ∀ a b : BH.Apartment,
      dist (BH.apartmentMap a) (BH.apartmentMap b) = BH.apartment.rootDistance a b) (t : Θ) :
    Isometry (ρ t) := by
  refine Isometry.of_dist_eq fun x y => ?_
  obtain ⟨g, a, b, rfl, rfl⟩ := commonApartments F H BH x y
  obtain ⟨c, e, he⟩ := hρ t
  change dist (ρ t (g • BH.apartmentMap a)) (ρ t (g • BH.apartmentMap b)) =
    dist (g • BH.apartmentMap a) (g • BH.apartmentMap b)
  rw [he.map_smul_apartmentMap g a, he.map_smul_apartmentMap g b, dist_smul, dist_smul,
    hapt, hapt, rootDistance_eq_of_transportedRoots_eq e he.transportedRoots_eq]

end IsThetaBuildingAction

end Langlands.Geometry.Building.MaximalUnramified
