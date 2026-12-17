import Langlands.AlgebraicGeometry.NormalizationDefect.Transport
import Langlands.AlgebraicGeometry.Modules.CoherentClosure
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizeAffine

/-! # The normalization quotient on an affine scheme -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Defect
open Modules.QuasicoherentLocal

section
variable {Y Z Y' Z' : Scheme.{u}} (ξ : Z ⟶ Y)

/-- The class of a function on the source of a morphism. -/
def functionClass (b : Γ(Z, ⊤)) : Γ(normalizationQuotient ξ, ⊤) :=
  ((normalizationQuotientπ ξ).app ⊤).hom b

theorem pull_functionClass {ξ' : Z' ⟶ Y'} {f : Y ⟶ Y'} {p : Z ⟶ Z'}
    (h : p ≫ ξ' = ξ ≫ f) (b : Γ(Z', ⊤)) :
    pull h (functionClass ξ' b) = functionClass ξ (p.appTop b) := by
  have hh := congrArg (fun t => (t.app ⊤).hom b) (transport_π h)
  change _ = functionClass ξ ((p.appLE ⊤ (p ⁻¹ᵁ ⊤) le_rfl).hom b) at hh
  rw [Scheme.Hom.appLE_eq_app] at hh
  exact hh

variable [IsAffine Y] [IsAffineHom ξ]

theorem functionClass_exact : Function.Exact ξ.appTop (functionClass ξ) := by
  have := isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  exact Stacks.Algebraization.affine_sections_cokernel_exact (structureToPushforward ξ)
    ⟨⊤, isAffineOpen_top _⟩

theorem functionClass_surjective : Function.Surjective (functionClass ξ) := by
  have := isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  have : (normalizationQuotient ξ).IsQuasicoherent := by unfold normalizationQuotient; infer_instance
  have : Epi (normalizationQuotientπ ξ) := by unfold normalizationQuotientπ; infer_instance
  exact surjective_app_of_epi (normalizationQuotientπ ξ) ⊤ (isAffineOpen_top _)

end

namespace Affine

variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

abbrev specMap (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

private def scalar (a : A) : Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv a

private theorem app_scalar (f : A →+* B) (a : A) :
    (specMap f).appTop (scalar a) = scalar (f a) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm) a

private theorem scalar_bijective : Function.Bijective (scalar (A := A)) :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv)

variable (K : Type u) [Field K] [Algebra K R] [Algebra R A] [Algebra R B]
  [Algebra K B] [IsScalarTower K R B] (f : A →ₐ[R] B)

/-- The structural projection through the affine base `Spec R`. -/
abbrev base (R A : Type u) [CommRing R] [CommRing A] [Algebra K R] [Algebra R A] :=
  Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))

/-- Project a coordinate function onto the global sections of the quotient sheaf. -/
def project : B →ₗ[K] NormalizationDefectSections (base K R A) (specMap f.toRingHom) where
  toFun b := functionClass (specMap f.toRingHom) (scalar b)
  map_add' b c := by
    unfold scalar functionClass
    rw [map_add, map_add]
  map_smul' k b := by
    have h : (specMap f.toRingHom).appTop (structureRingHom (base K R A) k) =
        scalar (algebraMap K B k) := by
      change (specMap f.toRingHom).appTop ((specMap (algebraMap R A)).appTop
        ((specMap (algebraMap K R)).appTop (scalar k))) = _
      rw [app_scalar, app_scalar, app_scalar]
      change scalar (f _) = _
      rw [f.commutes, ← IsScalarTower.algebraMap_apply]
    have hs : scalar (k • b) = (specMap f.toRingHom).appTop
        (structureRingHom (base K R A) k) * scalar b := by
      rw [h, Algebra.smul_def]
      exact map_mul (Scheme.ΓSpecIso (.of B)).inv.hom _ _
    rw [hs]
    let ξ := specMap f.toRingHom
    let := ξ.appTop.hom.toAlgebra
    let g : Γ(Spec (.of B), ⊤) →ₗ[Γ(Spec (.of A), ⊤)] Γ(normalizationQuotient ξ, ⊤) :=
      ((normalizationQuotientπ ξ).val.app (.op ⊤)).hom
    exact g.map_smul (structureRingHom (base K R A) k) (scalar b)

theorem project_surjective : Function.Surjective (project K f) :=
  (functionClass_surjective _).comp scalar_bijective.surjective

theorem project_ker :
    (LinearMap.range f.toLinearMap).restrictScalars K = LinearMap.ker (project K f) := by
  ext b
  change (∃ a, f a = b) ↔ functionClass (specMap f.toRingHom) (scalar b) = 0
  rw [functionClass_exact]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨scalar a, app_scalar f.toRingHom a⟩
  · rintro ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := scalar_bijective.surjective a
    rw [app_scalar] at ha
    exact ⟨a, scalar_bijective.injective ha⟩

/-- Global sections of the sheaf cokernel identify with the algebra quotient
on an affine scheme. The equivalence is linear over the ground field. -/
def quotientEquiv :
    (B ⧸ LinearMap.range f.toLinearMap) ≃ₗ[K]
      NormalizationDefectSections (base K R A) (specMap f.toRingHom) :=
  (Submodule.Quotient.restrictScalarsEquiv K (LinearMap.range f.toLinearMap)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (project_ker K f) ≪≫ₗ
      (project K f).quotKerEquivOfSurjective (project_surjective K f)

@[simp] theorem quotientEquiv_mk (b : B) :
    quotientEquiv K f (Submodule.Quotient.mk b) = project K f b := rfl

theorem project_natural (s : A →+* A) (t : B →+* B)
    (h : specMap t ≫ specMap f.toRingHom = specMap f.toRingHom ≫ specMap s)
    (b : B) : pull h (project K f b) = project K f (t b) := by
  change pull h (functionClass _ (scalar b)) = functionClass _ (scalar (t b))
  rw [pull_functionClass, app_scalar]

end Affine
end Langlands.AlgebraicGeometry.Defect
