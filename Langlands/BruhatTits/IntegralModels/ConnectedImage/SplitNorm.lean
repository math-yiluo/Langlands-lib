import Langlands.GroupScheme.Torus.WeilRestrictionSplitNorm
import Langlands.GroupScheme.Torus.GaloisNormRational
import Langlands.BruhatTits.IntegralModels.Transport.Model

/-! # The norm of split coordinates on rational points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.BruhatTits.IntegralModels

namespace ConnectedImage

private theorem inverse_via_coefficients {A B C D : Type u} [Mul A] [Mul B] [Mul C] [Mul D]
    (a : A ≃* C) (b : D ≃* C) (c : B ≃* D) (e : A ≃* B)
    (h : ∀ x, c (e x) = b.symm (a x)) (w : B) :
    e.symm w = a.symm (b (c w)) := by
  apply a.injective
  rw [MulEquiv.apply_symm_apply]
  have hw := h (e.symm w)
  rw [MulEquiv.apply_symm_apply] at hw
  exact (b.eq_symm_apply.mp hw).symm

section Coordinates

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  (I : Type u) [Fintype I] (G : GroupScheme (Spec (CommRingCat.of L)))
  (σ : G ≅ splitTorus (Spec (CommRingCat.of L)) I)

local notation "S" => WeilGm.groupScheme (CommRingCat.of k) (I → L)

private def pointFromSplitCoordinates (y : rationalPoints S) : rationalPoints G :=
  rationalPoints.map σ.inv
    ((splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of L)))).symm
      (MulEquiv.piUnits (WeilGm.rationalUnitsEquiv k (I → L) y)))

private theorem pointFromSplitCoordinates_surjective :
    Function.Surjective (pointFromSplitCoordinates k L I G σ) :=
  (((Grp.forget _).mapIso σ).homToEquiv).symm.surjective.comp
    ((splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of L)))).symm.surjective.comp
      ((WeilGm.rationalUnitsEquiv k (I → L)).trans
        (MulEquiv.piUnits (M := fun _ : I => L))).surjective)

open Langlands.Geometry.Building in
private theorem mem_characterValuationKernel_iff_exists_of_coordinates
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (P : rationalPoints S → Prop)
    (hP : ∀ y, P y ↔ ∀ i, v ((WeilGm.rationalUnitsEquiv k (I → L) y : I → L) i) = 1)
    (x : rationalPoints G) :
    x ∈ characterValuationKernel v G ↔ ∃ y, P y ∧ pointFromSplitCoordinates k L I G σ y = x := by
  have h (y : rationalPoints S) : pointFromSplitCoordinates k L I G σ y ∈
      characterValuationKernel v G ↔ P y :=
    (WeilGm.map_inv_mem_characterValuationKernel_iff σ v
      (MulEquiv.piUnits (WeilGm.rationalUnitsEquiv k (I → L) y))).trans (hP y).symm
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := pointFromSplitCoordinates_surjective k L I G σ x
    exact ⟨y, (h y).mp hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (h y).mpr hy

end Coordinates

section Norm

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [IsGalois k L] (I : Type u) [Fintype I]
  (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left]
  [IsAffine (baseChanged k L T.toGrp).X.left]
  [LocallyOfFiniteType (baseChanged k L T.toGrp).X.hom]
  (σ : baseChanged k L T.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I)

local notation "Tₗ" => baseChanged k L T.toGrp
local notation "W" => AffineWeil.groupScheme k L Tₗ
local notation "S" => WeilGm.groupScheme (CommRingCat.of k) (I → L)
local notation "splitHom" => WeilGm.splitWeilHom k L I Tₗ σ
local notation "pointEquiv" => GaloisNorm.rationalPointsEquiv k L T
local notation "normHom" => GaloisNorm.norm k L T

private def splitNormHom : S ⟶ T.toGrp :=
  splitHom ≫ normHom

omit [IsAffine T.X.left] in
private theorem rationalPointsEquiv_symm_apply (w : rationalPoints W) :
    (pointEquiv).symm w = (rationalCoeffEquiv L Tₗ).symm
      (AffineWeil.basePointsEquiv k L Tₗ (rationalCoeffEquiv k W w)) :=
  inverse_via_coefficients (rationalCoeffEquiv L Tₗ)
    (AffineWeil.basePointsEquiv k L Tₗ) (rationalCoeffEquiv k W)
    (pointEquiv) (GaloisNorm.rationalPointsEquiv_coeff k L T) w

omit [IsAffine T.X.left] in
private theorem rationalPointsEquiv_symm_map_splitWeilHom (y : rationalPoints S) :
    (pointEquiv).symm (rationalPoints.map splitHom y) = pointFromSplitCoordinates k L I Tₗ σ y :=
  (rationalPointsEquiv_symm_apply k L T (rationalPoints.map splitHom y)).trans
    (WeilGm.rationalCoeffEquiv_symm_basePointsEquiv_splitWeilHom k L I Tₗ σ y)

private theorem map_norm_eq_of_preimage (w : rationalPoints W) (x : rationalPoints Tₗ)
    (hx : (pointEquiv).symm w = x) :
    rationalPoints.map normHom w = rationalNorm k L T x :=
  (congrArg (rationalPoints.map normHom) ((pointEquiv).symm_apply_eq.mp hx)).trans
    (GaloisNorm.norm_rationalPoints k L T x)

private theorem map_splitWeilHom_comp_norm (y : rationalPoints S) :
    rationalPoints.map (splitNormHom k L I T σ) y =
      rationalNorm k L T (pointFromSplitCoordinates k L I Tₗ σ y) :=
  (rationalPoints_map_comp_apply_of_ring splitHom normHom y).trans
    (map_norm_eq_of_preimage k L T _ _
      (rationalPointsEquiv_symm_map_splitWeilHom k L I T σ y))

end Norm

section Points

attribute [local instance high] Function.algebra
  IntermediateField.instAlgebraSubtypeMem_1 IntermediateField.instModuleSubtypeMem_1
attribute [local instance 1500] Module.Projective.of_free Module.Free.of_divisionRing

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [FiniteDimensional (inertiaFixedField F) L] [IsGalois (inertiaFixedField F) L]
  (I : Type u) [Fintype I] [DecidableEq I]
  (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
  [IsAffine (baseChanged (inertiaFixedField F) L T.toGrp).X.left]
  [LocallyOfFiniteType (baseChanged (inertiaFixedField F) L T.toGrp).X.hom]
  (σ : baseChanged (inertiaFixedField F) L T.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I)

/-- The homomorphism `Res_{(I → L)/K} 𝔾ₘ ⟶ T`: split coordinates followed by the norm. -/
def normMap : WeilGm.groupScheme (CommRingCat.of (inertiaFixedField F)) (I → L) ⟶ T.toGrp :=
  splitNormHom (inertiaFixedField F) L I T σ

/-- The point of `T(L)` attached to a rational point of `Res_{(I → L)/K} 𝔾ₘ`: its split
coordinates are the coordinates of the corresponding unit of `I → L`. -/
def splitPoint
    (y : rationalPoints (WeilGm.groupScheme (CommRingCat.of (inertiaFixedField F)) (I → L))) :
    rationalPoints (baseChanged (inertiaFixedField F) L T.toGrp) :=
  pointFromSplitCoordinates (inertiaFixedField F) L I
    (baseChanged (inertiaFixedField F) L T.toGrp) σ y

set_option maxRecDepth 4096 in
omit [DecidableEq I] in
/-- On rational points, the homomorphism is the rational norm of `splitPoint`. -/
theorem map_normMap
    (y : rationalPoints (WeilGm.groupScheme (CommRingCat.of (inertiaFixedField F)) (I → L))) :
    rationalPoints.map (normMap F L I T σ) y =
      rationalNorm (inertiaFixedField F) L T (splitPoint F L I T σ y) := by
  exact @map_splitWeilHom_comp_norm (inertiaFixedField F) L _ _
    (IntermediateField.instAlgebraSubtypeMem_1 L) _ _ I _ T _ _ _ σ y

open Langlands.Geometry.Building in
omit [IsAffine T.X.left] [IsAffine (baseChanged (inertiaFixedField F) L T.toGrp).X.left]
  [LocallyOfFiniteType (baseChanged (inertiaFixedField F) L T.toGrp).X.hom]
  [IsGalois (inertiaFixedField F) L] [DecidableEq I] in
/-- The character-valuation kernel is the image of the points whose corresponding unit has
valuation one in every coordinate. -/
theorem mem_characterValuationKernel_iff_exists_of_splitPoint
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (P : rationalPoints (WeilGm.groupScheme (CommRingCat.of (inertiaFixedField F)) (I → L)) → Prop)
    (hP : ∀ y, P y ↔ ∀ i, v
      ((WeilGm.rationalUnitsEquiv (inertiaFixedField F) (I → L) y : I → L) i) = 1)
    (x : rationalPoints (baseChanged (inertiaFixedField F) L T.toGrp)) :
    x ∈ characterValuationKernel v (baseChanged (inertiaFixedField F) L T.toGrp) ↔
      ∃ y, P y ∧ splitPoint F L I T σ y = x := by
  exact @mem_characterValuationKernel_iff_exists_of_coordinates (inertiaFixedField F) L _ _
    (IntermediateField.instAlgebraSubtypeMem_1 L) _ I _
    (baseChanged (inertiaFixedField F) L T.toGrp) σ Γ₀ _ v P hP x

end Points

end ConnectedImage

end Langlands.BruhatTits.IntegralModels
