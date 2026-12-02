import Langlands.CategoryTheory.DerivedConeTriangle
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback
import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution

/-!
# Comparison from the cochain mapping cone to the derived cone triangle
-/

noncomputable section

universe w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Pretriangulated

namespace Langlands.DerivedCone

open Functor DerivedCategory CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [IsGrothendieckAbelian.{w} C]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

variable (C) in
private def kInjectiveResolutionAsKInjectives : CochainComplex C ℤ ⥤ KInjectives C :=
  ObjectProperty.lift _ (kInjectiveResolutionFunctor.{w} C) fun K =>
    isKInjective_kInjectiveResolutionFunctor_obj.{w} C K

variable (C) in
private def kInjectiveResolutionQIso : (Q : CochainComplex C ℤ ⥤ DerivedCategory C) ≅
    kInjectiveResolutionFunctor.{w} C ⋙ Q :=
  let α := whiskerRight (toKInjectiveResolution.{w} C) Q
  have : IsIso α := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    exact (isIso_Q_map_iff_quasiIso C _).2 (monoQuasiIso_toKInjectiveResolution_app.{w} C K).2
  asIso α

/-- The natural map from the image of the mapping cone triangle of each complex to the derived
cone triangle. It applies the cone construction to the functorial K-injective resolution. -/
def derivedConeTriangleUnit :
    mappingConeTriangleFunctor τ ⋙ Q.mapTriangle ⟶ Q ⋙ derivedConeTriangle τ :=
  whiskerRight (toKInjectiveResolution.{w} C) (mappingConeTriangleFunctor τ ⋙ Q.mapTriangle) ≫
    whiskerLeft (kInjectiveResolutionAsKInjectives.{w} C) (derivedConeTriangleFac τ).inv ≫
    whiskerRight (kInjectiveResolutionQIso.{w} C).inv (derivedConeTriangle τ)

private theorem cancel_resolution_comparisons {A B : Type*} [Category* A] [Category* B]
    (T : A ⥤ B) {X Y : A} {U V : B} (e : X ≅ Y) (c : T.obj Y ≅ V) (m : U ⟶ V) :
    (m ≫ c.inv ≫ T.map e.inv) ≫ T.map e.hom ≫ c.hom = m := by
  simp only [Category.assoc, ← map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

private theorem derivedConeTriangleUnit_app_fac (K : CochainComplex C ℤ) :
    (derivedConeTriangleUnit τ).app K ≫
        (derivedConeTriangle τ).map (Q.map ((toKInjectiveResolution.{w} C).app K)) ≫
        (derivedConeTriangleFac τ).hom.app ((kInjectiveResolutionAsKInjectives.{w} C).obj K) =
      (mappingConeTriangleFunctor τ ⋙ Q.mapTriangle).map ((toKInjectiveResolution.{w} C).app K) :=
  cancel_resolution_comparisons (derivedConeTriangle τ) ((kInjectiveResolutionQIso.{w} C).app K)
    ((derivedConeTriangleFac τ).app ((kInjectiveResolutionAsKInjectives.{w} C).obj K)) _

private theorem derivedConeTriangleUnit_app_fac_of_isKInjective (I : CochainComplex C ℤ)
    [I.IsKInjective] :
    (derivedConeTriangleUnit τ).app I ≫
        (derivedConeTriangleFac τ).hom.app (KInjectives.mk I) = 𝟙 _ := by
  let r := ObjectProperty.homMk (P := fun K : CochainComplex C ℤ => K.IsKInjective)
    (X := KInjectives.mk I) (Y := (kInjectiveResolutionAsKInjectives.{w} C).obj I)
    ((toKInjectiveResolution.{w} C).app I)
  have h := (derivedConeTriangleFac τ).hom.naturality r
  have hr : IsIso ((kInjectiveConeTriangle τ).map r) :=
    isInvertedBy_kInjectiveConeTriangle τ r (by
      exact (HomologicalComplex.mem_quasiIso_iff _).2
        (monoQuasiIso_toKInjectiveResolution_app.{w} C I).2)
  exact (cancel_mono ((kInjectiveConeTriangle τ).map r)).1
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
      ((derivedConeTriangleUnit_app_fac τ I).trans (Category.id_comp _).symm)))

/-- On K-injective complexes the comparison is the inverse of `derivedConeTriangleFac`. -/
theorem derivedConeTriangleUnit_app_of_isKInjective (I : CochainComplex C ℤ) [I.IsKInjective] :
    (derivedConeTriangleUnit τ).app I =
      (derivedConeTriangleFac τ).inv.app (KInjectives.mk I) :=
  (cancel_mono ((derivedConeTriangleFac τ).hom.app (KInjectives.mk I))).1
    ((derivedConeTriangleUnit_app_fac_of_isKInjective τ I).trans
      (Iso.inv_hom_id_app (derivedConeTriangleFac τ) (KInjectives.mk I)).symm)

private theorem unit_component_congr {E : Type*} [Category* E]
    {U₀ U₁ V₀ V₁ W₀ W₁ : E} (g : U₀ ⟶ U₁) (f : V₀ ⟶ V₁) (d : W₀ ⟶ W₁)
    (u : U₀ ⟶ V₀) (c : V₁ ⟶ U₁) (p : V₀ ⟶ W₀) (p' : V₁ ⟶ W₁)
    (r : U₀ ⟶ W₀) (i : U₁ ⟶ W₁)
    (h₁ : u ≫ f ≫ c = g) (h₂ : p' = c ≫ i) (h₃ : f ≫ p' = p ≫ d)
    (h₄ : g ≫ i = r ≫ d) [Mono d] : u ≫ p = r := by
  apply (cancel_mono d).1
  rw [Category.assoc, ← h₃, h₂, reassoc_of% h₁, h₄]

/-- The first component of the cone comparison is the computation unit for `F`. -/
theorem derivedConeTriangleUnit_hom₁ (K : CochainComplex C ℤ) :
    ((derivedConeTriangleUnit τ).app K).hom₁ ≫
        (derivedConeTriangleπ₁Iso τ).hom.app (Q.obj K) = F.rightDerivedFunctorUnitQ K := by
  let e := (toKInjectiveResolution.{w} C).app K
  have : QuasiIso e := (monoQuasiIso_toKInjectiveResolution_app.{w} C K).2
  have h₁ := congrArg TriangleMorphism.hom₁ (derivedConeTriangleUnit_app_fac τ K)
  simp only [comp_hom₁] at h₁
  have h₂ := derivedConeTriangleπ₁Iso_hom_app τ ((kInjectiveResolutionFunctor.{w} C).obj K)
  rw [← rightDerivedFunctorUnitQ_eq] at h₂
  exact unit_component_congr _ _ _ _ _ _ _ _ _ h₁ h₂
    ((derivedConeTriangleπ₁Iso τ).hom.naturality (Q.map e))
    (rightDerivedFunctorUnitQ_naturality F e)

/-- The second component of the cone comparison is the computation unit for `G`. -/
theorem derivedConeTriangleUnit_hom₂ (K : CochainComplex C ℤ) :
    ((derivedConeTriangleUnit τ).app K).hom₂ ≫
        (derivedConeTriangleπ₂Iso τ).hom.app (Q.obj K) = G.rightDerivedFunctorUnitQ K := by
  let e := (toKInjectiveResolution.{w} C).app K
  have : QuasiIso e := (monoQuasiIso_toKInjectiveResolution_app.{w} C K).2
  have h₁ := congrArg TriangleMorphism.hom₂ (derivedConeTriangleUnit_app_fac τ K)
  simp only [comp_hom₂] at h₁
  have h₂ := derivedConeTriangleπ₂Iso_hom_app τ ((kInjectiveResolutionFunctor.{w} C).obj K)
  rw [← rightDerivedFunctorUnitQ_eq] at h₂
  exact unit_component_congr _ _ _ _ _ _ _ _ _ h₁ h₂
    ((derivedConeTriangleπ₂Iso τ).hom.naturality (Q.map e))
    (rightDerivedFunctorUnitQ_naturality G e)

/-- The cone comparison is invertible when both right derived functors are computed on the
complex. -/
theorem isIso_derivedConeTriangleUnit_app (K : CochainComplex C ℤ)
    (hF : IsIso (F.rightDerivedFunctorUnitQ K)) (hG : IsIso (G.rightDerivedFunctorUnitQ K)) :
    IsIso ((derivedConeTriangleUnit τ).app K) := by
  have hi₁ := (congrArg IsIso (derivedConeTriangleUnit_hom₁ τ K)).mpr hF
  have hi₂ := (congrArg IsIso (derivedConeTriangleUnit_hom₂ τ K)).mpr hG
  have h₁ := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    (Iso.isIso_hom ((derivedConeTriangleπ₁Iso τ).app (Q.obj K))) hi₁
  have h₂ := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    (Iso.isIso_hom ((derivedConeTriangleπ₂Iso τ).app (Q.obj K))) hi₂
  have h₃ := isIso₃_of_isIso₁₂ ((derivedConeTriangleUnit τ).app K)
    (DerivedCategory.mappingCone_triangle_distinguished _) (derivedConeTriangle_distinguished τ _)
    h₁ h₂
  exact Triangle.isIso_of_isIsos _ h₁ h₂ h₃

end Langlands.DerivedCone
