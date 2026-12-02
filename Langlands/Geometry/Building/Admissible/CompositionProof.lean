import Langlands.Geometry.Building.Admissible.CompositionStatement
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly

/-!
# Composites of admissible maps (KP Fact 14.0.2): proof

This module proves `Langlands.Geometry.Building.AdmissibleCompositionStatement`. If `Φ₁` is
`f₁`-admissible and `Φ₂` is `f₂`-admissible, then `Φ₂ ∘ Φ₁` is `f₁ ≫ f₂`-admissible, for maps
of enlarged buildings and for maps of reduced buildings.

* `IsChartTorusMap.comp`: the two chart squares compose, through `φ₁ ≫ φ₂`.
* `IsAdmissibleMap.comp` and `IsAdmissibleEnlargedMap.comp`: composites of admissible maps.
* `admissibleComposition`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₁.X.hom]
  [IsAffineHom G₂.X.hom] [IsAffineHom G₃.X.hom]
  {B₁ : ValuationBuildingData G₁} {B₂ : ValuationBuildingData G₂}
  {B₃ : ValuationBuildingData G₃} {f₁ : G₁ ⟶ G₂} {f₂ : G₂ ⟶ G₃}

/-- If `f₁` maps `g S₁ g⁻¹` into `h S₂ h⁻¹` through `φ₁` and `f₂` maps `h S₂ h⁻¹` into
`h' S₃ h'⁻¹` through `φ₂`, then `f₁ ≫ f₂` maps `g S₁ g⁻¹` into `h' S₃ h'⁻¹` through
`φ₁ ≫ φ₂`. -/
theorem IsChartTorusMap.comp {g : rationalPoints G₁} {h : rationalPoints G₂}
    {h' : rationalPoints G₃} {φ₁ : B₁.S ⟶ B₂.S} {φ₂ : B₂.S ⟶ B₃.S}
    (h₁ : IsChartTorusMap B₁ B₂ f₁ g h φ₁) (h₂ : IsChartTorusMap B₂ B₃ f₂ h h' φ₂) :
    IsChartTorusMap B₁ B₃ (f₁ ≫ f₂) g h' (φ₁ ≫ φ₂) := by
  unfold IsChartTorusMap at h₁ h₂ ⊢
  calc B₁.i ≫ (G₁.innerIso g).hom ≫ f₁ ≫ f₂
      = (B₁.i ≫ (G₁.innerIso g).hom ≫ f₁) ≫ f₂ := by simp only [Category.assoc]
    _ = CommGroupScheme.groupHom φ₁ ≫ (B₂.i ≫ (G₂.innerIso h).hom ≫ f₂) := by
        rw [h₁]; simp only [Category.assoc]
    _ = CommGroupScheme.groupHom φ₁ ≫ CommGroupScheme.groupHom φ₂ ≫ B₃.i ≫
          (G₃.innerIso h').hom := by rw [h₂]
    _ = CommGroupScheme.groupHom (φ₁ ≫ φ₂) ≫ B₃.i ≫ (G₃.innerIso h').hom := by
        rw [← Category.assoc]; rfl

/-- KP Fact 14.0.2 for reduced buildings: the composite of an `f₁`-admissible map and an
`f₂`-admissible map is `f₁ ≫ f₂`-admissible. -/
theorem IsAdmissibleMap.comp {Φ₁ : B₁.ReducedBuilding → B₂.ReducedBuilding}
    {Φ₂ : B₂.ReducedBuilding → B₃.ReducedBuilding} (hΦ₁ : IsAdmissibleMap B₁ B₂ f₁ Φ₁)
    (hΦ₂ : IsAdmissibleMap B₂ B₃ f₂ Φ₂) : IsAdmissibleMap B₁ B₃ (f₁ ≫ f₂) (Φ₂ ∘ Φ₁) where
  map_smul g y := by
    simp only [Function.comp_apply, hΦ₁.map_smul, hΦ₂.map_smul, rationalPoints.map_comp_apply]
  apartment g := by
    obtain ⟨h, φ₁, hφ₁, a₁, ha₁, hv₁⟩ := hΦ₁.apartment g
    obtain ⟨h', φ₂, hφ₂, a₂, ha₂, hv₂⟩ := hΦ₂.apartment h
    refine ⟨h', φ₁ ≫ φ₂, hφ₁.comp hφ₂, a₂ ∘ a₁, fun x => ?_, fun v x => ?_⟩
    · simp only [Function.comp_apply, ha₁, ha₂]
    · simp only [Function.comp_apply, hv₁, hv₂, cocharacterMapReal_comp, LinearMap.comp_apply]

/-- KP Fact 14.0.2 for enlarged buildings: the composite of an `f₁`-admissible map and an
`f₂`-admissible map is `f₁ ≫ f₂`-admissible. -/
theorem IsAdmissibleEnlargedMap.comp {Φ₁ : B₁.EnlargedBuilding → B₂.EnlargedBuilding}
    {Φ₂ : B₂.EnlargedBuilding → B₃.EnlargedBuilding}
    (hΦ₁ : IsAdmissibleEnlargedMap B₁ B₂ f₁ Φ₁) (hΦ₂ : IsAdmissibleEnlargedMap B₂ B₃ f₂ Φ₂) :
    IsAdmissibleEnlargedMap B₁ B₃ (f₁ ≫ f₂) (Φ₂ ∘ Φ₁) where
  map_smul g y := by
    simp only [Function.comp_apply, hΦ₁.map_smul, hΦ₂.map_smul, rationalPoints.map_comp_apply]
  apartment g := by
    obtain ⟨h, φ₁, hφ₁, a₁, ha₁, hv₁⟩ := hΦ₁.apartment g
    obtain ⟨h', φ₂, hφ₂, a₂, ha₂, hv₂⟩ := hΦ₂.apartment h
    refine ⟨h', φ₁ ≫ φ₂, hφ₁.comp hφ₂, a₂ ∘ a₁, fun x => ?_, fun v x => ?_⟩
    · simp only [Function.comp_apply, ha₁, ha₂]
    · simp only [Function.comp_apply, hv₁, hv₂, cocharacterMapReal_comp, LinearMap.comp_apply]

end ValuationBuildingData

open ValuationBuildingData

/-- KP Fact 14.0.2: composites of admissible maps of enlarged and of reduced buildings are
admissible for the composite homomorphism. -/
theorem admissibleComposition : AdmissibleCompositionStatement.{u} := by
  intro F _ _ _ _ G₁ G₂ G₃ _ _ _ B₁ B₂ B₃ f₁ f₂
  exact ⟨fun _ _ hΦ₁ hΦ₂ => hΦ₁.comp hΦ₂, fun _ _ hΦ₁ hΦ₂ => hΦ₁.comp hΦ₂⟩

end Langlands.Geometry.Building
