import Langlands.Geometry.Building.KPDegenerateCosetOnBuildingStatement
import Langlands.Geometry.Building.KPDegenerateCosetProof
import Langlands.Geometry.Building.KPParahoricContractionProof

/-! # Reduction of the deeper-intersection criterion to one apartment -/

noncomputable section

universe u

open CategoryTheory
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ParahoricBuildingData.LieFiltrationData

/-- A deeper intersection of a Moy–Prasad Lie coset on the reduced building gives
a cocharacter-nilpotent representative. -/
theorem degenerateCosetOfDeeperIntersectionOnBuilding :
    DegenerateCosetOfDeeperIntersectionOnBuildingStatement.{u} := by
  intro F _ _ _ _ G _ P hCommon L hL _ x y r s hrs X hX ⟨Y, hY, hYX⟩
  change ∀ x y : P.ReducedBuilding, ∃ (g : rationalPoints G) (a b : P.Apartment),
    g • P.apartmentMap a = x ∧ g • P.apartmentMap b = y at hCommon
  obtain ⟨g, a, b, rfl, rfl⟩ := hCommon x y
  rw [lieFiltrationOnBuilding_smul_apartmentMap] at hX hY
  rw [← map_adjoint_lieFiltrationPlusOnBuilding,
    lieFiltrationPlusOnBuilding_apartmentMap] at hYX ⊢
  obtain ⟨X₀, hX₀, rfl⟩ := Submodule.mem_map.mp hX
  obtain ⟨Y₀, hY₀, rfl⟩ := Submodule.mem_map.mp hY
  rw [← map_sub] at hYX
  obtain ⟨Z₀, hZ₀, hZ⟩ := Submodule.mem_map.mp hYX
  have hdiff : Y₀ - X₀ ∈ L.lieFiltrationPlusReal a r := by
    have heq := congrArg (GenericLie.adjoint 𝒪[F] g⁻¹) hZ
    simp only [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one] at heq
    exact heq ▸ hZ₀
  obtain ⟨N, ⟨ν, hν⟩, hN⟩ :=
    degenerateCosetOfDeeperIntersection.{u} F G P L a b r s hrs X₀ hX₀ ⟨Y₀, hY₀, hdiff⟩
  refine ⟨GenericLie.adjoint 𝒪[F] g N, ⟨ν ≫ (G.innerIso g).hom, ?_⟩, ?_⟩
  · exact adjoint_mem_cocharacterPositiveLie_innerIso ν g hν
  · rw [← map_sub]
    exact Submodule.mem_map.mpr ⟨_, hN, rfl⟩

end Langlands.Geometry.Building
