import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.Geometry.Building.TameDescent.SemilinearRigidity
import Langlands.Geometry.Building.TameDescent.TowerAction
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure
import Mathlib.FieldTheory.Galois.Basic

/-! # The quotient action on the upper fixed points of a building tower -/

noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped Langlands.GaloisCohomology.Local.IntermediateFieldStructure

namespace Langlands.Geometry.Building.KPBuildingAssignment

variable {𝔅 : KPBuildingAssignment.{u}}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [FiniteDimensional F L] [ValuativeExtension F L]
  {U : IntermediateField F L}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {hG : IsConnectedReductive G}

local notation "Gᵤ" => baseChanged F U G
local notation "hGᵤ" => isConnectedReductive_baseChanged F U G hG
local notation "C" => 𝔅.baseChangeBuildingData F U G hG
local notation "D" => 𝔅.baseChangeBuildingData U L Gᵤ hGᵤ
local notation "Upper" => 𝔅.baseChangeBuildingData F L G hG
local notation "c" => 𝔅.towerBuildingComparison F U L G hG

variable (𝔅 F L U G hG) in
/-- The upper descent map expressed in the direct upper building. -/
def towerUpperMap (emb : (C).ReducedBuilding → (D).ReducedBuilding) :
    (C).ReducedBuilding → (Upper).ReducedBuilding := (c).equiv ∘ emb

local notation "upperMap" => 𝔅.towerUpperMap F L U G hG

variable {ρ : (L ≃ₐ[F] L) →* Equiv.Perm (𝔅.baseChangeBuilding F L G hG)}
  {e : ℕ} {emb : 𝔅.baseChangeBuilding F U G hG →
    𝔅.baseChangeBuilding U L (baseChanged F U G) (isConnectedReductive_baseChanged F U G hG)}

local notation "relativeAction" => 𝔅.relativeGaloisBuildingAction F U L G hG

/-- The upper map in the direct building is equivariant for relative extension of points. -/
theorem towerUpperMap_smul
    (h : 𝔅.IsTameDescentEmbedding U L Gᵤ hGᵤ e (relativeAction ρ) emb)
    (g : rationalPoints Gᵤ) (x : (C).ReducedBuilding) :
    (upperMap emb) (g • x) = relativeRationalExtend F U L G g • (upperMap emb) x := by
  change (c).equiv (emb (g • x)) = relativeRationalExtend F U L G g • (c).equiv (emb x)
  rw [h.equivariant, (c).isEquivariantBuildingIso.2, towerBaseChangeIso_map_rationalExtend]

/-- The image in the direct building is the fixed set of the relative automorphisms. -/
theorem range_towerUpperMap
    (h : 𝔅.IsTameDescentEmbedding U L Gᵤ hGᵤ e (relativeAction ρ) emb) :
    Set.range ((upperMap emb)) = {y | ∀ δ : L ≃ₐ[U] L, ρ (δ.restrictScalars F) y = y} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ δ
    have hx : ∀ τ, relativeAction ρ τ (emb x) = emb x := h.range_eq.le ⟨x, rfl⟩
    change ρ (δ.restrictScalars F) ((c).equiv (emb x)) = (c).equiv (emb x)
    rw [← towerBuildingComparison_relativeGaloisBuildingAction, hx δ]
  · intro hy
    have hz : (c).equiv.symm y ∈ Set.range emb := by
      rw [h.range_eq]
      intro δ
      apply (c).equiv.injective
      rw [towerBuildingComparison_relativeGaloisBuildingAction, Equiv.apply_symm_apply]
      exact hy δ
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, by change (c).equiv (emb x) = y; rw [hx, Equiv.apply_symm_apply]⟩

variable [Normal F U]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [FiniteDimensional F L] [ValuativeExtension F L] in
private theorem conjugate_relative_aut (σ : L ≃ₐ[F] L) (δ : L ≃ₐ[U] L) :
    ∃ δ' : L ≃ₐ[U] L, δ'.restrictScalars F = σ⁻¹ * δ.restrictScalars F * σ := by
  let r : (L ≃ₐ[F] L) →* (U ≃ₐ[F] U) := AlgEquiv.restrictNormalHom U
  let k := σ⁻¹ * δ.restrictScalars F * σ
  have hk : k ∈ U.fixingSubgroup := by
    rw [← U.restrictNormalHom_ker]
    change r k = 1
    have hd : r (δ.restrictScalars F) = 1 := GaloisPoint.restrictNormal_relativeAut F U L δ
    simp only [k, map_mul, map_inv, hd, mul_one, inv_mul_cancel]
  exact ⟨U.fixingSubgroupEquiv ⟨k, hk⟩, AlgEquiv.ext fun _ => rfl⟩

/-- The quotient acts on the fixed set through the Galois building action on the
lower base change. The two maps agree by semilinear rigidity on the lower building. -/
theorem towerUpperMap_galois (h𝔅 : 𝔅.IsValid)
    (hρ : 𝔅.IsGaloisBuildingAction F L G hG ρ)
    {ρᵤ : (U ≃ₐ[F] U) →* Equiv.Perm (C).ReducedBuilding}
    (hρᵤ : 𝔅.IsGaloisBuildingAction F U G hG ρᵤ)
    (h : 𝔅.IsTameDescentEmbedding U L Gᵤ hGᵤ e (relativeAction ρ) emb)
    (σ : L ≃ₐ[F] L) (x : (C).ReducedBuilding) :
    ρ σ ((upperMap emb) x) = (upperMap emb) (ρᵤ (σ.restrictNormal U) x) := by
  let τ := σ.restrictNormal U
  let θ (g : rationalPoints Gᵤ) := rationalConjugate F L G σ (relativeRationalExtend F U L G g)
  let M₁ := ρ σ ∘ (upperMap emb)
  let M₂ := (upperMap emb) ∘ ρᵤ τ
  have heq₁ (g : rationalPoints Gᵤ) (y : (C).ReducedBuilding) :
      M₁ (g • y) = θ g • M₁ y := by
    change ρ σ ((upperMap emb) (g • y)) = _
    rw [towerUpperMap_smul h, (hρ σ).2]
    rfl
  have heq₂ (g : rationalPoints Gᵤ) (y : (C).ReducedBuilding) :
      M₂ (g • y) = θ g • M₂ y := by
    change (upperMap emb) (ρᵤ τ (g • y)) = _
    rw [(hρᵤ τ).2, towerUpperMap_smul h, relativeRationalExtend_rationalConjugate]
    rfl
  have hI : Function.Injective ((upperMap emb)) := (c).equiv.injective.comp h.injective
  have hM₂ : Function.Injective M₂ := hI.comp (ρᵤ τ).injective
  have hr₂ : Set.range M₂ = Set.range ((upperMap emb)) :=
    (ρᵤ τ).surjective.range_comp _
  have hsub : Set.range M₁ ⊆ Set.range M₂ := by
    rw [hr₂, range_towerUpperMap h]
    rintro y ⟨z, rfl⟩ δ
    obtain ⟨δ', hδ'⟩ := conjugate_relative_aut σ δ
    have hz := (range_towerUpperMap h).le ⟨z, rfl⟩ δ'
    have hmul : δ.restrictScalars F * σ = σ * δ'.restrictScalars F := by
      simp only [hδ', ← mul_assoc, mul_inv_cancel, one_mul]
    change ρ (δ.restrictScalars F) (ρ σ ((upperMap emb) z)) = ρ σ ((upperMap emb) z)
    change (ρ (δ.restrictScalars F) * ρ σ) ((upperMap emb) z) = _
    rw [← map_mul, hmul, map_mul]
    exact congrArg (ρ σ) hz
  have ha (g : rationalPoints Gᵤ) : Nonempty ((C).ApartmentMapFactorization Upper ((upperMap emb)) g) := by
    obtain ⟨k, _, a, _, ha, _⟩ := h.apartments g
    refine ⟨⟨rationalPoints.map (towerBaseChangeIso F U L G).hom k * (c).target,
      (c).chart.toAffineMap.comp a, fun z => ?_⟩⟩
    change (c).equiv (emb ((C).translatedApartmentMap g z)) = _
    rw [ha, (c).translatedApartmentMap]
    rfl
  have ha₁ : Nonempty ((C).ApartmentMapFactorization Upper M₁ 1) := by
    obtain ⟨a⟩ := ha 1
    obtain ⟨g, b, hb⟩ := (hρ σ).1.exists_affineEquiv a.target
    exact ⟨a.comp ⟨g, b.toAffineMap, hb⟩⟩
  have ha₂ : Nonempty ((C).ApartmentMapFactorization Upper M₂ 1) := by
    obtain ⟨g, b, hb⟩ := (hρᵤ τ).1.exists_affineEquiv 1
    let b' : (C).ApartmentMapFactorization C (ρᵤ τ) 1 := ⟨g, b.toAffineMap, hb⟩
    obtain ⟨a⟩ := ha g
    exact ⟨b'.comp a⟩
  have hm := (h𝔅 U Gᵤ hGᵤ).eq_of_semilinear_of_affine
    (h𝔅 L (baseChanged F L G) (isConnectedReductive_baseChanged F L G hG))
    heq₁ heq₂ hM₂ hsub ha₁ ha₂
  exact congrFun hm x

/-- Successive fixed-point descent has image the full fixed set, by surjectivity of
restriction from the entire Galois group to the quotient. -/
theorem range_towerDescentMap [Normal F L] (h𝔅 : 𝔅.IsValid)
    (hρ : 𝔅.IsGaloisBuildingAction F L G hG ρ)
    {ρᵤ : (U ≃ₐ[F] U) →* Equiv.Perm (C).ReducedBuilding}
    (hρᵤ : 𝔅.IsGaloisBuildingAction F U G hG ρᵤ)
    {emb₁ : 𝔅.building F G hG → (C).ReducedBuilding}
    (h₁ : 𝔅.IsTameDescentEmbedding F U G hG 1 ρᵤ emb₁)
    (h₂ : 𝔅.IsTameDescentEmbedding U L Gᵤ hGᵤ e (relativeAction ρ) emb) :
    Set.range ((upperMap emb) ∘ emb₁) = {y | ∀ σ, ρ σ y = y} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ σ
    have hx : ∀ τ, ρᵤ τ (emb₁ x) = emb₁ x := h₁.range_eq.le ⟨x, rfl⟩
    change ρ σ ((upperMap emb) (emb₁ x)) = (upperMap emb) (emb₁ x)
    rw [towerUpperMap_galois h𝔅 hρ hρᵤ h₂, hx]
  · intro hy
    obtain ⟨z, rfl⟩ : y ∈ Set.range ((upperMap emb)) := (range_towerUpperMap h₂).ge
      (fun δ => hy (δ.restrictScalars F))
    have hz : z ∈ Set.range emb₁ := by
      rw [h₁.range_eq]
      intro τ
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := U) (E := L) τ
      change σ.restrictNormal U = τ at hσ
      rw [← hσ]
      apply (c).equiv.injective.comp h₂.injective
      change (upperMap emb) (ρᵤ (σ.restrictNormal U) z) = (upperMap emb) z
      rw [← towerUpperMap_galois h𝔅 hρ hρᵤ h₂]
      exact hy σ
    obtain ⟨x, rfl⟩ := hz
    exact ⟨x, rfl⟩

end Langlands.Geometry.Building.KPBuildingAssignment
