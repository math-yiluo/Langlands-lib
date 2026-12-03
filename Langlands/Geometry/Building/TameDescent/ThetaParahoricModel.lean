import Langlands.BruhatTits.IntegralModels.UnramifiedFullModelConstruction
import Langlands.Geometry.Building.UnramifiedVertexMaximalBoundedProof
import Langlands.Geometry.Building.UnramifiedFiniteVertexFixerAssembly
import Langlands.GroupScheme.IntegralModel.MaximalBoundedConstruction
import Langlands.GroupScheme.IntegralModel.SmoothIntersectionConstruction
import Langlands.GroupScheme.IntegralModel.FiniteIndexEnlargementProof
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.RelativeIdentityComponentMap
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Geometry.Building.TameDescent.FiniteGroupChartAction
import Langlands.GroupScheme.IntegralModel.ActionLift

/-! # Action on the integral models of a stable bounded subset -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.BruhatTits.IntegralModels.RelativeComponentModelData

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {H : GroupScheme (Spec (CommRingCat.of K))}
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H}

/-- An action on the full model preserves the neutral integral-point subgroup. -/
theorem neutral_integralPoints_stable (D : RelativeComponentModelData R K H)
    (a : D.full.ActionLift θ) (t : Θ) (g : rationalPoints H)
    (hg : g ∈ D.neutral.integralPoints) :
    rationalPoints.map (θ t).asIso.hom g ∈ D.neutral.integralPoints := by
  rw [← D.neutralPoints_eq] at hg ⊢
  obtain ⟨x, hx, hxg⟩ := (D.mem_neutralPoints_iff g).mp hg
  let φ : D.full.Hom D.full (θ t).asIso.hom := ⟨(a.action t).asIso.hom, a.generic_comm t⟩
  refine (D.mem_neutralPoints_iff _).mpr ⟨rationalPoints.map φ.hom x, hx.comp φ.hom, ?_⟩
  rw [φ.integralPointMap_naturality, hxg]

end Langlands.BruhatTits.IntegralModels.RelativeComponentModelData

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H} {BH : BuildingData F H}
    {ρ : Θ →* Equiv.Perm BH.ReducedBuilding}

set_option maxHeartbeats 1000000 in
/-- A nonempty bounded subset in a translated apartment that is stable under the building
 action has a full fixer model and its relative identity component with lifted actions. -/
theorem exists_thetaStableParahoricModel (hρ : IsThetaBuildingAction F θ BH ρ)
    (g : rationalPoints H) (Ω : Set BH.Apartment) (hne : Ω.Nonempty)
    (hb : ∀ f : BH.Apartment →ᵃ[ℝ] ℝ, BddAbove (f '' Ω))
    (hΩ : ∀ t, Set.MapsTo (ρ t) ((fun x => g • BH.apartmentMap x) '' Ω)
      ((fun x => g • BH.apartmentMap x) '' Ω)) :
    ∃ D : RelativeComponentModelData (fixedFieldIntegers F) (inertiaFixedField F) H,
      D.full.integralPoints = characterValuationKernel (valuation F) H ⊓
        BH.pointwiseFixer ((fun x => g • BH.apartmentMap x) '' Ω) ∧
      Nonempty (D.full.ActionLift θ) ∧ Nonempty (D.neutral.ActionLift θ) := by
  obtain ⟨D, hD⟩ := exists_relativeComponentModelData_of_vertexInputs
    vertexOneStabilizerMaximalBounded finiteVertexFixerApproximation
    maximalBoundedIntegralModel IntegralModel.smoothIntersection
    IntegralModel.finiteIndexEnlargement F H BH g Ω hne hb
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  have hDstable (t : Θ) (p : rationalPoints H) (hp : p ∈ D.full.integralPoints) :
      rationalPoints.map (θ t).asIso.hom p ∈ D.full.integralPoints := by
    rw [hD] at hp ⊢
    refine ⟨map_characterValuationKernel_le (valuation F) (θ t).asIso.hom
      ⟨p, hp.1, rfl⟩, ?_⟩
    have hfix : p ∈ BH.apartment.pointwiseFixer ((fun x => g • BH.apartmentMap x) '' Ω) := hp.2
    change rationalPoints.map (θ t).asIso.hom p ∈
      BH.apartment.pointwiseFixer ((fun x => g • BH.apartmentMap x) '' Ω)
    rw [BH.apartment.mem_pointwiseFixer] at hfix ⊢
    intro z hz
    have h := congrArg (ρ t) (hfix (ρ t⁻¹ z) (hΩ t⁻¹ hz))
    have ht : ρ t (ρ t⁻¹ z) = z := by
      change (ρ t * ρ t⁻¹) z = z
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    simpa only [hρ.map_smul, ht] using h
  obtain ⟨a⟩ := D.full.nonempty_actionLift_of_stable D.full_smooth hext θ hDstable
  exact ⟨D, hD, ⟨a⟩,
    D.neutral.nonempty_actionLift_of_stable D.neutral_smooth hext θ
      (D.neutral_integralPoints_stable a)⟩

end Langlands.Geometry.Building.MaximalUnramified
