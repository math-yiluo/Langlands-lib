import Langlands.Shimura.PEL.HarrisKottwitzCoefficientExtension
import Langlands.Geometry.EtaleInverseImageCoherence

/-! # Extending coefficient transitions along morphisms of trait models -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Geometry EtaleDerivedSections EtaleInverseImage

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Transition

variable {X₁ X₂ U₁ U₂ : Scheme.{u}} {R : Type u} [CommRing R]
  (g₁ : U₁ ⟶ X₁) (g₂ : U₂ ⟶ X₂) (k : U₁ ⟶ U₂) (A : X₁ ⟶ X₂) (hA : g₁ ≫ A = k ≫ g₂)
  {J : Type v} [Category.{w} J]
  (𝓜₁ : J ⥤ ModuleSheaf X₁ R) (𝓜₂ : J ⥤ ModuleSheaf X₂ R)
  {D₁ : J ⥤ ModuleSheaf U₁ R} {D₂ : J ⥤ ModuleSheaf U₂ R}
  (e₁ : 𝓜₁ ⋙ inverseImage g₁ R ≅ D₁) (e₂ : 𝓜₂ ⋙ inverseImage g₂ R ≅ D₂)
  (τ : D₂ ⋙ inverseImage k R ⟶ D₁)

/-- The map `g₁^* A^* 𝓜₂ ⟶ g₁^* 𝓜₁` at `r` determined by a transition `τ : k^* D₂ ⟶ D₁`
of generic coefficients, read through the comparisons `e₁`, `e₂` and the square
`g₁ ≫ A = k ≫ g₂`. -/
def modelGenericTransition (r : J) :
    (inverseImage g₁ R).obj ((inverseImage A R).obj (𝓜₂.obj r)) ⟶
      (inverseImage g₁ R).obj (𝓜₁.obj r) :=
  (projectionInverseImageIso R A (k ≫ g₂) g₁ hA).hom.app (𝓜₂.obj r) ≫
    (projectionInverseImageIso R g₂ (k ≫ g₂) k rfl).inv.app (𝓜₂.obj r) ≫
      (inverseImage k R).map (e₂.hom.app r) ≫ τ.app r ≫ e₁.inv.app r

theorem modelGenericTransition_naturality {r s : J} (φ : r ⟶ s) :
    (inverseImage g₁ R).map ((inverseImage A R).map (𝓜₂.map φ)) ≫
        modelGenericTransition g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ s =
      modelGenericTransition g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ r ≫
        (inverseImage g₁ R).map (𝓜₁.map φ) := by
  have h₁ := (projectionInverseImageIso R A (k ≫ g₂) g₁ hA).hom.naturality (𝓜₂.map φ)
  have h₂ := (projectionInverseImageIso R g₂ (k ≫ g₂) k rfl).inv.naturality (𝓜₂.map φ)
  have h₃ := congrArg (fun t => (inverseImage k R).map t) (e₂.hom.naturality φ)
  have h₄ := τ.naturality φ
  have h₅ := e₁.inv.naturality φ
  simp only [Functor.comp_map, CategoryTheory.Functor.map_comp] at h₁ h₂ h₃ h₄ h₅
  simp only [modelGenericTransition, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]
  (p₁ : U₁ ⟶ Spec (.of K)) (f₁ : X₁ ⟶ Spec (.of O)) [Smooth f₁]
  (sq₁ : IsPullback g₁ p₁ f₁ (Spec.algebraMap O K))
  (h𝓜₁ : ∀ r, IsFiniteLocallyConstantEtaleSheaf (𝓜₁.obj r))

include sq₁ h𝓜₁ in
private theorem modelTransition_exists (r : J) :
    ∃ σ : (inverseImage A R).obj (𝓜₂.obj r) ⟶ 𝓜₁.obj r,
      (inverseImage g₁ R).map σ = modelGenericTransition g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ r :=
  (inverseImage_map_bijective_of_smoothTrait p₁ f₁ g₁ sq₁ (h𝓜₁ r)).2 _

/-- Let `X₁` be smooth over a discrete valuation ring `O` with generic fibre `g₁ : U₁ ⟶ X₁`
over the fraction field, let `A : X₁ ⟶ X₂` and `g₂ : U₂ ⟶ X₂` satisfy
`g₁ ≫ A = k ≫ g₂`, and let `𝓜₁` be a diagram of finite locally constant étale sheaves. A
transition `τ : k^* D₂ ⟶ D₁` of generic coefficient diagrams with comparisons
`𝓜ᵢ|_{Uᵢ} ≅ Dᵢ` extends uniquely to a natural transformation `A^* 𝓜₂ ⟶ 𝓜₁`. -/
def modelCoefficientTransition : 𝓜₂ ⋙ inverseImage A R ⟶ 𝓜₁ where
  app r := (modelTransition_exists g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ p₁ f₁ sq₁ h𝓜₁ r).choose
  naturality r s φ := by
    apply (inverseImage_map_bijective_of_smoothTrait p₁ f₁ g₁ sq₁ (h𝓜₁ s)).1
    change (inverseImage g₁ R).map ((inverseImage A R).map (𝓜₂.map φ) ≫ _) =
      (inverseImage g₁ R).map (_ ≫ 𝓜₁.map φ)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      (modelTransition_exists g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ p₁ f₁ sq₁ h𝓜₁ r).choose_spec,
      (modelTransition_exists g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ p₁ f₁ sq₁ h𝓜₁ s).choose_spec]
    exact modelGenericTransition_naturality g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ φ

/-- On the generic fibre, the extended transition is the generic transition. -/
theorem inverseImage_modelCoefficientTransition_app (r : J) :
    (inverseImage g₁ R).map
        ((modelCoefficientTransition g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ p₁ f₁ sq₁ h𝓜₁).app r) =
      modelGenericTransition g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ r :=
  (modelTransition_exists g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ p₁ f₁ sq₁ h𝓜₁ r).choose_spec

include sq₁ h𝓜₁ in
/-- The extended transition is the only map of model diagrams restricting to the generic
transition. -/
theorem modelCoefficientTransition_unique (σ : 𝓜₂ ⋙ inverseImage A R ⟶ 𝓜₁)
    (hσ : ∀ r, (inverseImage g₁ R).map (σ.app r) =
      modelGenericTransition g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ r) :
    σ = modelCoefficientTransition g₁ g₂ k A hA 𝓜₁ 𝓜₂ e₁ e₂ τ p₁ f₁ sq₁ h𝓜₁ := by
  refine NatTrans.ext (funext fun r => ?_)
  apply (inverseImage_map_bijective_of_smoothTrait p₁ f₁ g₁ sq₁ (h𝓜₁ r)).1
  rw [hσ, inverseImage_modelCoefficientTransition_app]

end Transition

end Langlands.Shimura.PEL.HarrisKottwitz
