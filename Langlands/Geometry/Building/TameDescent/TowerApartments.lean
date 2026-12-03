import Langlands.Geometry.Building.TameDescent.TowerFixedPoints
import Langlands.Geometry.Building.KPLocalCoordinateCharacterCongruence
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Reductive.PinningScalarCoherence
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly

/-! # Composition of the apartment comparisons in a tower -/

noncomputable section

universe u

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace
open scoped Langlands.GaloisCohomology.Local.IntermediateFieldStructure

namespace Langlands.GroupScheme.GaloisPointComparison

open Langlands.Geometry.Building (splitCocharacterBaseChange splitCocharacterBaseChange_tmul)

variable {F U L : Type u} [Field F] [Field U] [Field L]
  [Algebra F U] [Algebra F L] [Algebra U L] [IsScalarTower F U L]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of U))}
  {R : CommGroupScheme (Spec (CommRingCat.of L))}

local notation "b₁" => baseMap F U
local notation "b₂" => baseMap U L
local notation "b" => baseMap F L

/-- The composite torus map, with source expressed as the direct scalar extension. -/
def towerTorusMap (f₁ : (CommGroupScheme.baseChange b₁).obj S ⟶ T)
    (f₂ : (CommGroupScheme.baseChange b₂).obj T ⟶ R) :
    (CommGroupScheme.baseChange b).obj S ⟶ R :=
  (Descent.commPullbackComparison b₁ b₂ b (baseMap_tower F U L) S).inv ≫
    (CommGroupScheme.baseChange b₂).map f₁ ≫ f₂

/-- The real cocharacter map of the composite torus map is the composite of the
cocharacter maps with both successive scalar extensions. -/
theorem cocharacterMapReal_towerTorusMap (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (f₁ : (CommGroupScheme.baseChange b₁).obj S ⟶ T)
    (f₂ : (CommGroupScheme.baseChange b₂).obj T ⟶ R) :
    (cocharacterMapReal (towerTorusMap f₁ f₂)).comp
        (splitCocharacterBaseChange (K := L) S hS).toLinearMap =
      ((cocharacterMapReal f₂).comp (splitCocharacterBaseChange (K := L) T hT).toLinearMap).comp
        ((cocharacterMapReal f₁).comp (splitCocharacterBaseChange (K := U) S hS).toLinearMap) := by
  apply LinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul r ν =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, splitCocharacterBaseChange_tmul,
      cocharacterMapReal_tmul]
    have hmap : cocharacterLattice.baseChange b₂ T (cocharacterLattice.baseChange b₁ S ν ≫ f₁) =
        cocharacterLattice.baseChange b₂ ((CommGroupScheme.baseChange b₁).obj S)
          (cocharacterLattice.baseChange b₁ S ν) ≫ (CommGroupScheme.baseChange b₂).map f₁ := by
      change (Gm.commBaseChangeIso b₂).inv ≫ (CommGroupScheme.baseChange b₂).map (_ ≫ f₁) = _
      rw [Functor.map_comp]
      exact (Category.assoc _ _ _).symm
    rw [hmap, ← Descent.cocharacterBaseChange_tower b₁ b₂ b (baseMap_tower F U L) S ν,
      towerTorusMap, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]

end Langlands.GroupScheme.GaloisPointComparison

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
local notation "Gᵤₗ" => baseChanged U L Gᵤ
local notation "Gₗ" => baseChanged F L G
local notation "B" => 𝔅.buildingData F G hG
local notation "C" => 𝔅.baseChangeBuildingData F U G hG
local notation "D" => 𝔅.baseChangeBuildingData U L Gᵤ hGᵤ
local notation "Upper" => 𝔅.baseChangeBuildingData F L G hG
local notation "c" => 𝔅.towerBuildingComparison F U L G hG
local notation "q" => CategoryTheory.Iso.hom (towerBaseChangeIso F U L G)
local notation "b₁" => baseMap F U
local notation "b₂" => baseMap U L
local notation "b" => baseMap F L

private theorem towerTorusMap_eq
    (g : rationalPoints G) (h : rationalPoints Gᵤ) (k : rationalPoints Gᵤₗ)
    (f₁ : (CommGroupScheme.baseChange b₁).obj (B).S ⟶ (C).S)
    (f₂ : (CommGroupScheme.baseChange b₂).obj (C).S ⟶ (D).S)
    (h₁ : CommGroupScheme.groupHom f₁ ≫ (C).i ≫ ((Gᵤ).innerIso h).hom =
      (GroupScheme.baseChange b₁).map (B).i ≫ ((Gᵤ).innerIso (rationalExtend F U G g)).hom)
    (h₂ : CommGroupScheme.groupHom f₂ ≫ (D).i ≫ ((Gᵤₗ).innerIso k).hom =
      (GroupScheme.baseChange b₂).map (C).i ≫ ((Gᵤₗ).innerIso (rationalExtend U L Gᵤ h)).hom) :
    CommGroupScheme.groupHom (towerTorusMap f₁ (f₂ ≫ (c).torus.hom)) ≫
        (Upper).i ≫ ((Gₗ).innerIso (rationalPoints.map q k * (c).target)).hom =
      (GroupScheme.baseChange b).map (B).i ≫ ((Gₗ).innerIso (rationalExtend F L G g)).hom := by
  let t := Descent.commPullbackComparison b₁ b₂ b (baseMap_tower F U L) (B).S
  let P := GroupScheme.baseChange b₂
  have t₁ : P.map (CommGroupScheme.groupHom f₁) ≫ P.map (C).i ≫
        ((Gᵤₗ).innerIso (rationalExtend U L Gᵤ h)).hom =
      P.map ((GroupScheme.baseChange b₁).map (B).i) ≫
        ((Gᵤₗ).innerIso (rationalExtend U L Gᵤ (rationalExtend F U G g))).hom := by
    simpa only [P, Functor.map_comp, baseChange_innerIso_hom,
      ← rationalExtend_eq_baseChangeBasePoint U L Gᵤ] using congrArg P.map h₁
  have t₂ : P.map ((GroupScheme.baseChange b₁).map (B).i) ≫ q =
      CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange b).map (B).i :=
    Descent.pullbackComparison_naturality b₁ b₂ b (baseMap_tower F U L) (B).i
  have hinner (m : rationalPoints Gᵤₗ) :
      q ≫ ((Gₗ).innerIso (rationalPoints.map q m)).hom = ((Gᵤₗ).innerIso m).hom ≫ q :=
    comp_innerIso_hom_comp q m
  have htorus : CommGroupScheme.groupHom (c).torus.hom ≫ (Upper).i ≫
      ((Gₗ).innerIso (rationalPoints.map q k * (c).target)).hom =
      (D).i ≫ ((Gᵤₗ).innerIso k).hom ≫ q := by
    rw [innerIso_mul_hom, reassoc_of% (c).torus_eq, hinner]
  change (CommGroupScheme.groupHom t.inv ≫
      P.map (CommGroupScheme.groupHom f₁) ≫ CommGroupScheme.groupHom f₂ ≫
        CommGroupScheme.groupHom (c).torus.hom) ≫ _ = _
  simp only [Category.assoc]
  rw [htorus, reassoc_of% h₂, reassoc_of% t₁, ← hinner, reassoc_of% t₂,
    towerBaseChangeIso_rationalExtend]
  change CommGroupScheme.groupHom t.inv ≫ CommGroupScheme.groupHom t.hom ≫ _ = _
  exact (Descent.pullbackComparison b₁ b₂ b (baseMap_tower F U L) (B).S.toGrp).inv_hom_id_assoc _

/-- The successive apartment comparisons compose with the product of their scale factors. -/
theorem HasTameApartmentComparison.tower {m n : ℕ}
    {emb₁ : 𝔅.building F G hG → 𝔅.baseChangeBuilding F U G hG}
    {emb₂ : 𝔅.baseChangeBuilding F U G hG → 𝔅.baseChangeBuilding U L Gᵤ hGᵤ}
    (h₁ : 𝔅.HasTameApartmentComparison F U G hG m emb₁)
    (h₂ : 𝔅.HasTameApartmentComparison U L Gᵤ hGᵤ n emb₂) :
    𝔅.HasTameApartmentComparison F L G hG (n * m)
      (𝔅.towerUpperMap F L U G hG emb₂ ∘ emb₁) := by
  intro g
  obtain ⟨h, f₁, a₁, hf₁, ha₁, hlin₁⟩ := h₁ g
  obtain ⟨k, f₂, a₂, hf₂, ha₂, hlin₂⟩ := h₂ h
  refine ⟨rationalPoints.map q k * (c).target, towerTorusMap f₁ (f₂ ≫ (c).torus.hom),
    (c).chart.toAffineMap.comp (a₂.comp a₁),
    towerTorusMap_eq g h k f₁ f₂ hf₁ hf₂, ?_, ?_⟩
  · intro x
    change (c).equiv (emb₂ (emb₁ ((B).translatedApartmentMap g x))) = _
    rw [ha₁, ha₂, (c).translatedApartmentMap]
    rfl
  · let Q₀ := (rootAnnihilator (B).i).mkQ
    let Q₁ := (rootAnnihilator (C).i).mkQ
    let Q₂ := (rootAnnihilator (D).i).mkQ
    let Q₃ := (rootAnnihilator (Upper).i).mkQ
    let v₁ := (cocharacterMapReal f₁).comp
      (splitCocharacterBaseChange (K := U) (B).S (B).isMaximalSplitTorus.1.1).toLinearMap
    let v₂ := (cocharacterMapReal f₂).comp
      (splitCocharacterBaseChange (K := L) (C).S (C).isMaximalSplitTorus.1.1).toLinearMap
    let v₃ := cocharacterMapReal (c).torus.hom
    let A₃ := (c).chart.linear.toLinearMap
    have hl₁ : a₁.linear.comp Q₀ = (m : ℝ) • Q₁.comp v₁ := hlin₁
    have hl₂ : a₂.linear.comp Q₁ = (n : ℝ) • Q₂.comp v₂ := hlin₂
    have hl₃ : A₃.comp Q₂ = Q₃.comp v₃ := (c).linear_eq
    have hcomp := cocharacterMapReal_towerTorusMap (L := L)
      (B).isMaximalSplitTorus.1.1 (C).isMaximalSplitTorus.1.1 f₁ (f₂ ≫ (c).torus.hom)
    rw [cocharacterMapReal_comp f₂ (c).torus.hom, LinearMap.comp_assoc] at hcomp
    rw [hcomp]
    apply LinearMap.ext
    intro v
    change A₃ (a₂.linear (a₁.linear (Q₀ v))) =
      ((n * m : ℕ) : ℝ) • Q₃ (v₃ (v₂ (v₁ v)))
    have h₁v : a₁.linear (Q₀ v) = (m : ℝ) • Q₁ (v₁ v) := DFunLike.congr_fun hl₁ v
    have h₂v : a₂.linear (Q₁ (v₁ v)) = (n : ℝ) • Q₂ (v₂ (v₁ v)) :=
      DFunLike.congr_fun hl₂ (v₁ v)
    have h₃v : A₃ (Q₂ (v₂ (v₁ v))) = Q₃ (v₃ (v₂ (v₁ v))) :=
      DFunLike.congr_fun hl₃ (v₂ (v₁ v))
    rw [h₁v, map_smul, h₂v, map_smul, map_smul, h₃v, smul_smul, Nat.cast_mul, mul_comm (m : ℝ)]

end Langlands.Geometry.Building.KPBuildingAssignment
