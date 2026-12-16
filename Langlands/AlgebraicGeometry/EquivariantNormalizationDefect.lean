import Langlands.AlgebraicGeometry.SimultaneousNormalizationInvariants
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The equivariant defect of a normalization

For a morphism `ξ : Z ⟶ Y` of schemes over a field `K`, a group `Γ` acting on `Y` and on `Z`
compatibly with `ξ` and the structure morphism, and a `K`-linear representation `V` of `Γ`, this
file defines the dimension of the `Γ`-invariants of `V ⊗_K H⁰(Y, ξ_* 𝒪_Z / 𝒪_Y)`.

For a cameral curve `Y`, its normalization `Z`, `V = 𝔱` and `Γ = W` this is the right-hand side
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollaire 4.9.4 (printed p. 70).
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry

section Transport

variable {Y Z Y' Z' : Scheme.{u}} (ξ : Z ⟶ Y) (ξ' : Z' ⟶ Y') (f : Y ⟶ Y') (f' : Z ⟶ Z')
  (h : f' ≫ ξ' = ξ ≫ f)

/-- For a commutative square `f' ≫ ξ' = ξ ≫ f`, the morphism `ξ'_* 𝒪_{Z'} ⟶ f_* ξ_* 𝒪_Z`
obtained by pushing forward `𝒪_{Z'} ⟶ f'_* 𝒪_Z` along `ξ'`. -/
def pushforwardStructureTransport :
    (Scheme.Modules.pushforward ξ').obj (SheafOfModules.unit Z'.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pushforward ξ).obj (SheafOfModules.unit Z.ringCatSheaf)) :=
  (Scheme.Modules.pushforward ξ').map (structureToPushforward f') ≫
    (Scheme.Modules.pushforwardComp f' ξ').hom.app _ ≫
    (Scheme.Modules.pushforwardCongr h).hom.app _ ≫
    (Scheme.Modules.pushforwardComp ξ f).inv.app _

/-- The transport `ξ'_* 𝒪_{Z'} ⟶ f_* ξ_* 𝒪_Z` is compatible with the structure morphisms
`𝒪_{Y'} ⟶ ξ'_* 𝒪_{Z'}` and `𝒪_{Y'} ⟶ f_* 𝒪_Y ⟶ f_* ξ_* 𝒪_Z`. -/
@[reassoc]
theorem structureToPushforward_comp_pushforwardStructureTransport :
    structureToPushforward ξ' ≫ pushforwardStructureTransport ξ ξ' f f' h =
      structureToPushforward f ≫ (Scheme.Modules.pushforward f).map (structureToPushforward ξ) := by
  refine Scheme.Modules.hom_ext _ _ (fun U => ?_)
  ext r
  exact (congrArg (fun φ => φ.hom r) (Scheme.Hom.congr_app h.symm U)).symm

/-- For a commutative square `f' ≫ ξ' = ξ ≫ f`, the induced morphism of normalization
quotients `ξ'_* 𝒪_{Z'} / 𝒪_{Y'} ⟶ f_* (ξ_* 𝒪_Z / 𝒪_Y)`. -/
def normalizationQuotientTransport :
    normalizationQuotient ξ' ⟶ (Scheme.Modules.pushforward f).obj (normalizationQuotient ξ) :=
  cokernel.desc _ (pushforwardStructureTransport ξ ξ' f f' h ≫
      (Scheme.Modules.pushforward f).map (normalizationQuotientπ ξ)) <|
    (structureToPushforward_comp_pushforwardStructureTransport_assoc ξ ξ' f f' h _).trans <|
      (congrArg (structureToPushforward f ≫ ·) ((Functor.map_comp _ _ _).symm.trans <|
        (congrArg (Scheme.Modules.pushforward f).map
          (cokernel.condition (structureToPushforward ξ))).trans
            (Functor.map_zero _ _ _))).trans comp_zero

end Transport

section Sections

variable {K : Type u} [Field K] {Y Z : Scheme.{u}}

/-- The `K`-algebra structure of the global functions on a scheme over `Spec K`. -/
def structureRingHom (y : Y ⟶ Spec (CommRingCat.of K)) : K →+* Γ(Y, ⊤) :=
  y.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

/-- The `K`-vector space `H⁰(Y, ξ_* 𝒪_Z / 𝒪_Y)` for a scheme `Y` over `Spec K`; the structure
morphism `y` is recorded to equip it with its `K`-module structure. -/
@[nolint unusedArguments]
def NormalizationDefectSections (_y : Y ⟶ Spec (CommRingCat.of K)) (ξ : Z ⟶ Y) : Type u :=
  Γ(normalizationQuotient ξ, ⊤)

variable (y : Y ⟶ Spec (CommRingCat.of K)) (ξ : Z ⟶ Y)

instance : AddCommGroup (NormalizationDefectSections y ξ) :=
  inferInstanceAs (AddCommGroup Γ(normalizationQuotient ξ, ⊤))

instance : Module K (NormalizationDefectSections y ξ) :=
  Module.compHom Γ(normalizationQuotient ξ, ⊤) (structureRingHom y)

variable {y ξ}

/-- An endomorphism `e` of `Y` over `Spec K` with a lift `e'` to `Z` acts on
`H⁰(Y, ξ_* 𝒪_Z / 𝒪_Y)` by pulling back sections along `e`. -/
def normalizationDefectMap (e : Y ⟶ Y) (e' : Z ⟶ Z) (h : e' ≫ ξ = ξ ≫ e) (hy : e ≫ y = y) :
    NormalizationDefectSections y ξ →ₗ[K] NormalizationDefectSections y ξ where
  toFun s := ((normalizationQuotientTransport ξ ξ e e' h).app ⊤).hom s
  map_add' s t := map_add _ s t
  map_smul' c s := by
    have key : (e.app ⊤).hom (structureRingHom y c) = structureRingHom y c :=
      congrArg (fun g => structureRingHom g c) hy
    refine (Scheme.Modules.Hom.app_smul (normalizationQuotientTransport ξ ξ e e' h)
      (structureRingHom y c) s).trans ?_
    change (show Γ(normalizationQuotient ξ, e ⁻¹ᵁ ⊤) from
      (e.app ⊤).hom (structureRingHom y c) • (show Γ(normalizationQuotient ξ, e ⁻¹ᵁ ⊤) from
        ((normalizationQuotientTransport ξ ξ e e' h).app ⊤).hom s)) = _
    rw [key]
    rfl

end Sections

section Defect

variable (K : Type u) [Field K] {Y Z : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of K))
  (ξ : Z ⟶ Y) {Γ : Type v} [Group Γ] (ρ : Γ →* Aut Y) (σ : Γ →* Aut Z)
  (hσ : ∀ g : Γ, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
  (hρ : ∀ g : Γ, (ρ g).asIso.hom ≫ y = y)
  {V : Type w} [AddCommGroup V] [Module K V] (τ : Γ →* (V ≃ₗ[K] V))

/-- The subspace of `V ⊗_K H⁰(Y, ξ_* 𝒪_Z / 𝒪_Y)` fixed by the diagonal action of `Γ`,
where `g` acts on sections through `ρ g⁻¹` and its lift `σ g⁻¹`. -/
def normalizationDefectInvariants :
    Submodule K (V ⊗[K] NormalizationDefectSections y ξ) :=
  ⨅ g : Γ, LinearMap.ker (TensorProduct.map (τ g).toLinearMap
    (normalizationDefectMap (ρ g⁻¹).asIso.hom (σ g⁻¹).asIso.hom (hσ g⁻¹) (hρ g⁻¹)) -
      LinearMap.id)

/-- The equivariant defect `dim_K (V ⊗_K H⁰(Y, ξ_* 𝒪_Z / 𝒪_Y))^Γ`. For the cameral curve,
`V = 𝔱` and `Γ = W` this is Ngô's expression (4.9.4) for `δ_a`. -/
def equivariantNormalizationDefect : ℕ :=
  Module.finrank K (normalizationDefectInvariants K y ξ ρ σ hσ hρ τ)

end Defect

end Langlands.AlgebraicGeometry
