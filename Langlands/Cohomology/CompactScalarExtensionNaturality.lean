import Langlands.Cohomology.CompactScalarExtensionMap
import Langlands.Cohomology.TopologicalCohomologyPullbackResolution

/-! # Naturality of the extension-of-scalars map for maps of spaces

`cohomologyPushforwardMap_naturality_left` and `_right` make cohomology pullback with a
direct-image coefficient map natural in the coefficients. `resRho_naturality` and
`baseChangeMap_naturality` show that `CompactScalarExtensionMap.resRho` and
`CompactScalarExtensionMap.baseChangeMap` turn such pullbacks into the maps induced on the
cohomology of global sections by a cochain map of acyclic resolutions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.CompactScalarExtensionNaturality

open Langlands.Sheaf TopologicalDerivedSections CompactDirectSum CompactScalarExtension
  CompactScalarExtensionMap

variable {X Y : TopCat.{u}}

section Pushforward

variable (R : Type u) [CommRing R] (f : X ⟶ Y) (n : ℕ)

/-- Cohomology pullback with a direct-image coefficient map is natural in the source sheaf. -/
theorem cohomologyPushforwardMap_naturality_left {A A' : TopCat.Sheaf (ModuleCat.{u} R) Y}
    {B : TopCat.Sheaf (ModuleCat.{u} R) X} (c : A ⟶ A')
    (a : A' ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj B) :
    (ordinaryCohomology Y R n).map c ≫ cohomologyPushforwardMap R f n a =
      cohomologyPushforwardMap R f n (c ≫ a) := by
  have hn := (cohomologyPullback R f n).naturality c
  simp only [Functor.comp_map] at hn
  simp only [cohomologyPushforwardMap, cohomologyPullbackMap]
  rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp,
    ← Adjunction.homEquiv_naturality_left_symm]

/-- Cohomology pullback with a direct-image coefficient map is natural in the target sheaf. -/
theorem cohomologyPushforwardMap_naturality_right {A : TopCat.Sheaf (ModuleCat.{u} R) Y}
    {B B' : TopCat.Sheaf (ModuleCat.{u} R) X}
    (a : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj B) (d : B ⟶ B') :
    cohomologyPushforwardMap R f n a ≫ (ordinaryCohomology X R n).map d =
      cohomologyPushforwardMap R f n
        (a ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map d) := by
  simp only [cohomologyPushforwardMap, cohomologyPullbackMap, Category.assoc, ← Functor.map_comp,
    ← Adjunction.homEquiv_naturality_right_symm]

end Pushforward

section Resolution

variable {K L : Type u} [Field K] [Field L] [Algebra K L] (f : X ⟶ Y)
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {FY : TopCat.Sheaf (ModuleCat.{u} L) Y} {FX : TopCat.Sheaf (ModuleCat.{u} L) X}
  {ΩY : CochainComplex (TopCat.Sheaf (ModuleCat.{u} L) Y) ℕ}
  {ΩX : CochainComplex (TopCat.Sheaf (ModuleCat.{u} L) X) ℕ}
  (εY : (CochainComplex.single₀ _).obj FY ⟶ ΩY) [QuasiIso εY]
  (εX : (CochainComplex.single₀ _).obj FX ⟶ ΩX) [QuasiIso εX]
  (hΩY : ∀ i n : ℕ, IsZero (((Γ Y L).rightDerived (n + 1)).obj (ΩY.X i)))
  (hΩX : ∀ i n : ℕ, IsZero (((Γ X L).rightDerived (n + 1)).obj (ΩX.X i)))
  (a : FY ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} L) f).obj FX)
  (k : ΩY ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{u} L) f).mapHomologicalComplex _).obj ΩX)
  (hk : εY.f 0 ≫ k.f 0 = a ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} L) f).map (εX.f 0))

/-- The restriction of scalars of a map into a direct image, as a map into the direct image of
the restriction of scalars. -/
abbrev resPushforward : (res Y K L).obj FY ⟶
    (TopCat.Sheaf.pushforward (ModuleCat.{u} K) f).obj ((res X K L).obj FX) :=
  (res Y K L).map a

/-- The restriction of scalars of a cochain map into a degreewise direct image. -/
abbrev resPushforwardComplex : ((res Y K L).mapHomologicalComplex _).obj ΩY ⟶
    ((TopCat.Sheaf.pushforward (ModuleCat.{u} K) f).mapHomologicalComplex _).obj
      (((res X K L).mapHomologicalComplex _).obj ΩX) :=
  ((res Y K L).mapHomologicalComplex _).map k

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [QuasiIso εY] [QuasiIso εX] in
include hk in
theorem resAug_comp_resPushforwardComplex :
    (CompactScalarExtensionMap.resAug (K := K) εY).f 0 ≫
        (resPushforwardComplex (K := K) f k).f 0 =
      resPushforward (K := K) f a ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} K) f).map
        ((CompactScalarExtensionMap.resAug (K := K) εX).f 0) := by
  simp only [CompactScalarExtensionMap.resAug, AcyclicResolution.mapResolutionAugmentation_f_zero]
  change (res Y K L).map (εY.f 0) ≫ (res Y K L).map (k.f 0) =
    (res Y K L).map a ≫
      (res Y K L).map ((TopCat.Sheaf.pushforward (ModuleCat.{u} L) f).map (εX.f 0))
  rw [← Functor.map_comp, hk, Functor.map_comp]

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [QuasiIso εY] [QuasiIso εX] in
/-- Global sections of the restricted cochain map are the restriction of scalars of global
sections of the cochain map. -/
theorem sectionsPushforwardMap_res :
    sectionsPushforwardMap K f (resPushforwardComplex (K := K) f k) =
      ((ModuleCat.restrictScalars.{u} (algebraMap K L)).mapHomologicalComplex _).map
        (sectionsPushforwardMap L f k) := by
  ext n : 1
  change (sectionsPushforwardMap K f (resPushforwardComplex (K := K) f k)).f n =
    (ModuleCat.restrictScalars.{u} (algebraMap K L)).map ((sectionsPushforwardMap L f k).f n)
  rw [sectionsPushforwardMap_f, sectionsPushforwardMap_f]
  rfl

include hk in
/-- **Naturality of `resRho`.** For a map `a` into a direct image and a cochain map `k` of
resolutions lying over it, `resRho` turns the pullback with coefficient map `res a` into the
homology of global sections of `k`. -/
theorem resRho_naturality (n : ℕ) :
    resRho (K := K) εY hΩY n ≫ (ModuleCat.restrictScalars.{u} (algebraMap K L)).map
        (HomologicalComplex.homologyMap (sectionsPushforwardMap L f k) n) =
      cohomologyPushforwardMap K f n (resPushforward (K := K) f a) ≫ resRho (K := K) εX hΩX n := by
  have := isIso_resolutionComparison_resAug (K := K) εY hΩY n
  have := isIso_resolutionComparison_resAug (K := K) εX hΩX n
  have hrc := resolutionComparison_cohomologyPushforwardMap K f
    (CompactScalarExtensionMap.resAug (K := K) εY) (CompactScalarExtensionMap.resAug (K := K) εX)
    (resPushforward (K := K) f a) (resPushforwardComplex (K := K) f k)
    (resAug_comp_resPushforwardComplex f εY εX a k hk) n
  rw [sectionsPushforwardMap_res] at hrc
  have hrc' : cohomologyPushforwardMap K f n (resPushforward (K := K) f a) ≫
      inv (AcyclicResolution.resolutionComparison (Γ X K)
        (CompactScalarExtensionMap.resAug (K := K) εX) n) =
      inv (AcyclicResolution.resolutionComparison (Γ Y K)
        (CompactScalarExtensionMap.resAug (K := K) εY) n) ≫
        HomologicalComplex.homologyMap
          (((ModuleCat.restrictScalars.{u} (algebraMap K L)).mapHomologicalComplex _).map
            (sectionsPushforwardMap L f k)) n := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, hrc, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [resRho, Category.assoc]
  rw [reassoc_of% hrc']
  congr 1
  exact (ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} L) (ComplexShape.up ℕ) n).map
      (sectionsPushforwardMap L f k)) (ModuleCat.restrictScalars.{u} (algebraMap K L))).symm

section BaseChange

variable {FYK : TopCat.Sheaf (ModuleCat.{u} K) Y} {FXK : TopCat.Sheaf (ModuleCat.{u} K) X}
  (φY : FYK ⟶ (res Y K L).obj FY) (φX : FXK ⟶ (res X K L).obj FX)
  (aK : FYK ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{u} K) f).obj FXK)
  (hφ : φY ≫ resPushforward (K := K) f a =
    aK ≫ (TopCat.Sheaf.pushforward (ModuleCat.{u} K) f).map φX)

include hk hφ in
/-- **Naturality of the extension-of-scalars map.** If the coefficient maps `a` (over `L`) and
`aK` (over `K`) are compatible with `φ`, and `k` is a cochain map of resolutions over `a`, then
`baseChangeMap` turns the base change of the pullback with coefficient map `aK` into the
homology of global sections of `k`. -/
theorem baseChangeMap_naturality (n : ℕ) :
    (baseChangeMap φX n (resRho (K := K) εX hΩX n)).comp
        (LinearMap.baseChange L (cohomologyPushforwardMap K f n aK).hom) =
      (HomologicalComplex.homologyMap (sectionsPushforwardMap L f k) n).hom.comp
        (baseChangeMap φY n (resRho (K := K) εY hΩY n)) := by
  have h₁ : (ordinaryCohomology Y K n).map φY ≫
      cohomologyPushforwardMap K f n (resPushforward (K := K) f a) =
      cohomologyPushforwardMap K f n aK ≫ (ordinaryCohomology X K n).map φX := by
    rw [cohomologyPushforwardMap_naturality_left, hφ, cohomologyPushforwardMap_naturality_right]
  have h₂ := resRho_naturality (K := K) f εY εX hΩY hΩX a k hk n
  have h₃ : (ordinaryCohomology Y K n).map φY ≫ resRho (K := K) εY hΩY n ≫
      (ModuleCat.restrictScalars.{u} (algebraMap K L)).map
        (HomologicalComplex.homologyMap (sectionsPushforwardMap L f k) n) =
      cohomologyPushforwardMap K f n aK ≫ (ordinaryCohomology X K n).map φX ≫
        resRho (K := K) εX hΩX n := by
    rw [h₂, ← Category.assoc, h₁, Category.assoc]
  refine LinearMap.ext fun t => TensorProduct.inductionOn t (fun l x => ?_)
    (fun t₁ t₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, baseChangeMap_tmul]
  erw [baseChangeMap_tmul]
  rw [map_smul]
  congr 1
  exact (congrArg (fun g => g.hom x) h₃).symm

end BaseChange

end Resolution

end Langlands.Cohomology.CompactScalarExtensionNaturality
