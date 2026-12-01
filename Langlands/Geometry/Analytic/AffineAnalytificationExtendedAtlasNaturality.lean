import Langlands.Geometry.Analytic.AffineAnalytificationExtendedAtlasComparison

/-! # Naturality of the affine comparison under ground-field extension -/

noncomputable section

open CategoryTheory Set
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u v w w'

namespace Langlands.Analytic.AffineAnalytification

open AffinoidAtlasPresentation PresentedAffinoidAlgebra
open LocalizedFunctorialityComparison (compatibleHom)
open LocalizedFunctorialityComparison.OriginalStrongMaps
  (coordinate_eq_algebraMap strongHom_eq_of_coordinate strongHom_pullback_algebraMap)

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type v) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L] {A : Type w} [CommRing A] [Algebra K A]
  {B : Type w'} [CommRing B] [Algebra K B]
  (P : FinitePolynomialPresentation K A) (Q : FinitePolynomialPresentation K B)
  (f : A →ₐ[K] B)

local notation "PL" => baseChangePresentation K L P
local notation "QL" => baseChangePresentation K L Q
local notation "Pext" => IndexedAffinoidAtlas.GroundFieldExtension.presentation K L (atlas K P)
local notation "Qext" => IndexedAffinoidAtlas.GroundFieldExtension.presentation K L (atlas K Q)
local notation "rK" R:max k:max => AnalyticAffineSpace.polyradius K (FinitePolynomialPresentation.arity R) k
local notation "rL" R:max k:max => AnalyticAffineSpace.polyradius L (FinitePolynomialPresentation.arity R) k
local notation "extendMap" => GroundFieldExtension.compatibleMap K L (compatibleHom P Q f)
local notation "baseChangeMapHom" => compatibleHom PL QL (Algebra.TensorProduct.map (AlgHom.id L L) f)
local notation "compareP" => extendedAtlasBaseChangeCompatibleHom K L P
local notation "compareQ" => extendedAtlasBaseChangeCompatibleHom K L Q

private theorem extendMap_pullback (i : ChartIndex K Q) (j : ChartIndex K P)
    (h : (extendMap).baseMap '' range ((Qext).atlas.chart i) ⊆ range ((Pext).atlas.chart j))
    (a : A) :
    (extendMap).pullback i j h (PresentedAffinoidAlgebra.GroundFieldExtension.iota K L
      (algebra K P j.val) (PolynomialLocus.algebraMap P (rK P j.val) a)) =
      PresentedAffinoidAlgebra.GroundFieldExtension.iota K L (algebra K Q i.val)
        (PolynomialLocus.algebraMap Q (rK Q i.val) (f a)) := by
  let F := compatibleHom P Q f
  let h₀ := (GroundFieldExtension.admissible_iff K L F.toStrongHom F.compatible i j).mp h
  let η := F.pullback i j h₀
  exact (PresentedAffinoidAlgebra.GroundFieldExtension.map_iota (L := L) η
    (PolynomialLocus.algebraMap P (rK P j.val) a)).trans
    (congrArg (PresentedAffinoidAlgebra.GroundFieldExtension.iota K L (algebra K Q i.val))
      (strongHom_pullback_algebraMap P Q f i j h₀ a))

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem baseChangeMapHom_pullback (i : ChartIndex L QL) (j : ChartIndex L PL)
    (h : (baseChangeMapHom).baseMap '' range ((presentation L QL).atlas.chart i) ⊆
      range ((presentation L PL).atlas.chart j)) (a : A) :
    (baseChangeMapHom).pullback i j h (PolynomialLocus.algebraMap PL (rL PL j.val) ((1 : L) ⊗ₜ[K] a)) =
      PolynomialLocus.algebraMap QL (rL QL i.val) ((1 : L) ⊗ₜ[K] f a) := by
  refine (strongHom_pullback_algebraMap PL QL (Algebra.TensorProduct.map (AlgHom.id L L) f)
    i j h ((1 : L) ⊗ₜ[K] a)).trans ?_
  exact congrArg (PolynomialLocus.algebraMap QL (rL QL i.val))
    (Algebra.TensorProduct.map_tmul (AlgHom.id L L) f 1 a)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem baseChangeCoordinate (j : ChartIndex L PL) (t : Fin P.arity) :
    coordinate L (algebra L PL j.val) t =
      PolynomialLocus.algebraMap PL (rL PL j.val) ((1 : L) ⊗ₜ[K] P.map (MvPolynomial.X t)) :=
  (coordinate_eq_algebraMap PL j.val t).trans
    (congrArg (PolynomialLocus.algebraMap PL (rL PL j.val)) (baseChangePresentation_map_X K L P t))

/-- The strong affine base-change comparison commutes with every induced
map of affine analytifications, as an equality of full compatible maps. -/
theorem extendedAtlasBaseChange_naturality :
    (extendMap).comp (compareP) = (compareQ).comp (baseChangeMapHom) := by
  apply CompatibleStrongHom.ext
  apply strongHom_eq_of_coordinate PL
  · intro z
    have hz : z ∈ ⋃₀ range (fun i => range ((Qext).atlas.chart i)) := by
      rw [(Qext).atlas.isNet_chartFamily.1.covers]
      exact mem_univ z
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hz
    exact ⟨i, hi⟩
  · intro i
    obtain ⟨j, hj⟩ := (extendMap).target_exists i
    obtain ⟨k, hk⟩ := (compareP).target_exists j
    obtain ⟨j', hj'⟩ := (compareQ).target_exists i
    obtain ⟨k', hk'⟩ := (baseChangeMapHom).target_exists j'
    let h₁ := (extendMap).toStrongHom.comp_admissible (compareP).toStrongHom i j k hj hk
    let h₂ := (compareQ).toStrongHom.comp_admissible (baseChangeMapHom).toStrongHom i j' k' hj' hk'
    refine ⟨k, h₁, k', h₂, fun t => ?_⟩
    let a := P.map (MvPolynomial.X t)
    let c := coordinate L (algebra L PL k.val) t
    let c' := coordinate L (algebra L PL k'.val) t
    let X := (Qext).atlas.algebra i
    have hleft := congrArg (fun g : BoundedAlgHom L (algebra L PL k.val) X => g c)
      (CompatibleStrongHom.comp_pullback (extendMap) (compareP) i j k hj hk h₁)
    have hright := congrArg (fun g : BoundedAlgHom L (algebra L PL k'.val) X => g c')
      (CompatibleStrongHom.comp_pullback (compareQ) (baseChangeMapHom) i j' k' hj' hk' h₂)
    have e₁ := (congrArg ((compareP).pullback j k hk) (baseChangeCoordinate K L P k t)).trans
      (extendedAtlasBaseChangeStrongHom_pullback_algebraMap K L P j k hk a)
    have e₂ := (congrArg ((baseChangeMapHom).pullback j' k' hk')
      (baseChangeCoordinate K L P k' t)).trans (baseChangeMapHom_pullback K L P Q f j' k' hk' a)
    exact (hleft.trans ((congrArg ((extendMap).pullback i j hj) e₁).trans
      (extendMap_pullback K L P Q f i j hj a))).trans
      (hright.trans ((congrArg ((compareQ).pullback i j' hj') e₂).trans
        (extendedAtlasBaseChangeStrongHom_pullback_algebraMap K L Q i j' hj' (f a)))).symm

section SmallFields

open SaturatedAtlasPresentation (localizationFunctor)

variable (K₀ L₀ : Type) [NontriviallyNormedField K₀] [IsUltrametricDist K₀] [CompleteSpace K₀]
  [NontriviallyNormedField L₀] [IsUltrametricDist L₀] [CompleteSpace L₀] [NormedAlgebra K₀ L₀]
  {A₀ : Type w} [CommRing A₀] [Algebra K₀ A₀]
  {B₀ : Type w'} [CommRing B₀] [Algebra K₀ B₀]
  (P₀ : FinitePolynomialPresentation K₀ A₀) (Q₀ : FinitePolynomialPresentation K₀ B₀)
  (f₀ : A₀ →ₐ[K₀] B₀)

/-- The actual localized scalar-extension comparison commutes with the localized
affine maps induced by arbitrary homomorphisms of the presented algebras. -/
theorem localizedScalarExtensionBaseChangeIso_naturality :
    (GroundFieldExtension.localizedFunctor K₀ L₀).map (localizedHom K₀ P₀ Q₀ f₀) ≫
      (localizedScalarExtensionBaseChangeIso K₀ L₀ P₀).hom =
    (localizedScalarExtensionBaseChangeIso K₀ L₀ Q₀).hom ≫
      localizedHom L₀ (baseChangePresentation K₀ L₀ P₀) (baseChangePresentation K₀ L₀ Q₀)
        (Algebra.TensorProduct.map (AlgHom.id L₀ L₀) f₀) := by
  let P := presentation K₀ P₀
  let Q := presentation K₀ Q₀
  let f := compatibleHom P₀ Q₀ f₀
  let fSat := (SaturatedAtlasPresentation.compatibleFunctor (K := K₀)).map
    (saturatedHom K₀ P₀ Q₀ f₀)
  let revP : CompatibleStrongHom P.saturatedPresentation P :=
    P.compatibleFromSaturationReindex (Equiv.refl P.atlas.Index)
  let revQ : CompatibleStrongHom Q.saturatedPresentation Q :=
    Q.compatibleFromSaturationReindex (Equiv.refl Q.atlas.Index)
  have hRev : fSat.comp revP = revQ.comp f :=
    compatibleFromSaturationReindex_natural (Equiv.refl Q.atlas.Index) (Equiv.refl P.atlas.Index) f
  let ext := GroundFieldExtension.compatibleFunctor.{0, 0, 0, 0} K₀ L₀
  let loc := CompatibleAtlasPresentation.saturationFunctor (K := L₀) ⋙ localizationFunctor
  let F := ext ⋙ loc
  let cP := extendedAtlasBaseChangeCompatibleHom K₀ L₀ P₀
  let cQ := extendedAtlasBaseChangeCompatibleHom K₀ L₀ Q₀
  let fL := compatibleHom (baseChangePresentation K₀ L₀ P₀) (baseChangePresentation K₀ L₀ Q₀)
    (Algebra.TensorProduct.map (AlgHom.id L₀ L₀) f₀)
  have h₁ : F.map fSat ≫ F.map revP = F.map revQ ≫ F.map f := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map hRev
  have h₂ : F.map f ≫ loc.map cP = loc.map cQ ≫ loc.map fL := by
    change loc.map (ext.map f) ≫ loc.map cP = _
    rw [← loc.map_comp, ← loc.map_comp]
    exact congrArg loc.map (extendedAtlasBaseChange_naturality K₀ L₀ P₀ Q₀ f₀)
  let compare := eqToIso (GroundFieldExtension.localizationFunctor_localizedFunctor K₀ L₀)
  have hr := compare.hom.naturality (saturatedHom K₀ P₀ Q₀ f₀)
  change (GroundFieldExtension.localizedFunctor K₀ L₀).map (localizedHom K₀ P₀ Q₀ f₀) ≫
      compare.hom.app (saturated K₀ P₀) = compare.hom.app (saturated K₀ Q₀) ≫ F.map fSat at hr
  change (GroundFieldExtension.localizedFunctor K₀ L₀).map (localizedHom K₀ P₀ Q₀ f₀) ≫
      (compare.hom.app (saturated K₀ P₀) ≫ F.map revP ≫ loc.map cP) =
    ((compare.hom.app (saturated K₀ Q₀) ≫ F.map revQ ≫ loc.map cQ) ≫ loc.map fL)
  simp only [Category.assoc, reassoc_of% hr, reassoc_of% h₁, h₂]

end SmallFields

end Langlands.Analytic.AffineAnalytification
