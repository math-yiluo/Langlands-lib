import Langlands.Global.InfiniteAdelicComplexLieCoordinates
import Langlands.Global.InfiniteAdelicLeviWeightBasis
import Langlands.Global.InfiniteAdelicTangentKernelBracket
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.Lie.SurjectiveDifferentialLifting
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality

/-! # Complex coordinates of the tangent Lie algebra at infinity -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme
open Langlands.Algebra.ComplexLieExtension
open scoped Langlands.GroupScheme.Lie.FieldLie

variable (F : Type u) [Field F] [NumberField F]

local notation "A∞" => InfiniteAdeleRing F
local notation "Place" => ArchimedeanGL.ComplexifiedPlace F

private def restrictedLinearEquiv {R A M N : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (e : M ≃ₗ[A] N) : RestrictScalars R A M ≃ₗ[R] RestrictScalars R A N where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_smul' r x := e.map_smul (algebraMap R A r)
    (RestrictScalars.addEquiv R A M x)

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "LieF" => Additive (lieKernel G F)
local notation "LieA" => RestrictScalars ℝ A∞ (A∞ ⊗[F] LieF)
local notation "TangentG" =>
  GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)

/-- The real tangent module at the identity, expressed as the scalar extension
of the rational Lie kernel to the infinite adele ring. -/
def tangentKernelTensorEquiv :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := realAlgebra F
    GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G) ≃ₗ[ℝ]
      RestrictScalars ℝ A∞ (A∞ ⊗[F] LieF) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := realAlgebra F
  let e := tangentKernelAdeleEquiv F hsmooth (tangentKernel_bijective F hsmooth)
  exact e.trans (restrictedLinearEquiv (R := ℝ) (Lie.kernelScalarExtension G A∞)).symm

theorem kernelScalarExtension_tangentKernelTensorEquiv
    (X : letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsmooth
      GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) :
    Lie.kernelScalarExtension G A∞ (tangentKernelTensorEquiv F hsmooth X) =
      Additive.ofMul (tangentKernel F hsmooth X) := by
  exact (Lie.kernelScalarExtension G A∞).apply_symm_apply _

set_option maxRecDepth 2048 in
/-- The dual-number tangent comparison is a real Lie equivalence. -/
def tangentKernelTensorLieEquiv :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    letI := realAlgebra F
    GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G) ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ A∞ (A∞ ⊗[F] LieF) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  refine { tangentKernelTensorEquiv F hsmooth with map_lie' := ?_ }
  intro X Y
  let e := tangentKernelTensorEquiv F hsmooth
  let toTensor := RestrictScalars.addEquiv ℝ A∞ (A∞ ⊗[F] LieF)
  apply (Lie.kernelScalarExtension G A∞).injective
  change Lie.kernelScalarExtension G A∞ (e ⁅X, Y⁆) =
    Lie.kernelScalarExtension G A∞ ⁅toTensor (e X), toTensor (e Y)⁆
  rw [Lie.kernelScalarExtension_lie]
  change Lie.kernelScalarExtension G A∞ (e ⁅X, Y⁆) =
    ⁅Lie.kernelScalarExtension G A∞ (e X), Lie.kernelScalarExtension G A∞ (e Y)⁆
  simp only [e, kernelScalarExtension_tangentKernelTensorEquiv]
  exact tangentKernel_lie F hsmooth X Y

/-- The complexification of the real tangent tensor comparison. -/
def complexifiedTangentTensorEquiv :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    letI := realAlgebra F
    (ℂ ⊗[ℝ] TangentG) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] LieA) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  let e := tangentKernelTensorLieEquiv F hsmooth
  exact { TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) e.toLinearEquiv with
    map_lie' := fun {x y} => (extendLieHom e.toLieHom).map_lie x y }

/-- Evaluation of the complexified comparison on a pure tensor. -/
theorem complexifiedTangentTensorEquiv_tmul
    (z : ℂ)
    (X : letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsmooth
      TangentG) :
    letI := realAlgebra F
    complexifiedTangentTensorEquiv F hsmooth (z ⊗ₜ[ℝ] X) =
      (z ⊗ₜ[ℝ] tangentKernelTensorEquiv F hsmooth X : ℂ ⊗[ℝ] LieA) := rfl

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {e : ℕ} (hsmoothH : SmoothOfRelativeDimension e H.X.hom)

/-- In tensor coordinates, the tangent map is the scalar extension of the
differential on the rational Lie kernels. -/
theorem tangentKernelTensorEquiv_natural (j : H ⟶ G)
    (X : letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F H hsmoothH
      GroupLieAlgebra 𝓘(ℝ, smoothModel F e) (InfiniteAdelicGroupPoints F H)) :
    letI := realAlgebra F
    tangentKernelTensorEquiv F hsmooth (pointTangent F hsmoothH hsmooth j X) =
      restrictedBaseChange (R := ℝ) (A := A∞) (Lie.targetMapLinear j F)
        (tangentKernelTensorEquiv F hsmoothH X) := by
  let := realAlgebra F
  apply (Lie.kernelScalarExtension G A∞).injective
  change Lie.kernelScalarExtension G A∞
    (tangentKernelTensorEquiv F hsmooth (pointTangent F hsmoothH hsmooth j X)) =
    Lie.kernelScalarExtension G A∞
      ((Lie.targetMapLinear j F).baseChange A∞ (tangentKernelTensorEquiv F hsmoothH X))
  rw [kernelScalarExtension_tangentKernelTensorEquiv,
    ← Lie.targetMapLinear_kernelScalarExtension, kernelScalarExtension_tangentKernelTensorEquiv]
  exact tangentKernel_pointTangent F hsmoothH hsmooth j X

/-- Complexification preserves naturality of the tangent tensor comparison. -/
theorem complexifiedTangentTensorEquiv_natural (j : H ⟶ G) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F H hsmoothH
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F H hsmoothH
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    letI := realAlgebra F
    ∀ X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F e) (InfiniteAdelicGroupPoints F H),
      complexifiedTangentTensorEquiv F hsmooth
          (extendLieHom (pointTangentLieHom F hsmoothH hsmooth j) X) =
        (restrictedBaseChange (R := ℝ) (A := A∞) (Lie.targetMapLinear j F)).baseChange ℂ
          (complexifiedTangentTensorEquiv F hsmoothH X) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hsmoothH
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  intro X
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [extendLieHom_tmul, complexifiedTangentTensorEquiv_tmul, LinearMap.baseChange_tmul]
    change z ⊗ₜ[ℝ] tangentKernelTensorEquiv F hsmooth (pointTangent F hsmoothH hsmooth j X) = _
    rw [tangentKernelTensorEquiv_natural]
  | add X Y hX hY =>
    simp only [map_add, hX, hY]

section Coordinates

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- The base change of an `F`-group to the lifted complex field at a
complexified infinite place. -/
def complexifiedPlaceGroup (A : GroupScheme (Spec (CommRingCat.of F))) (v : Place) :
    GroupScheme (Spec (CommRingCat.of (ULift.{u} ℂ))) :=
  letI := complexifiedPlaceAlgebra F v
  (GroupScheme.baseChange (algebraBaseMap F (ULift.{u} ℂ))).obj A

instance complexifiedPlaceGroup_isAffineHom
    (A : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom A.X.hom] (v : Place) :
    IsAffineHom (complexifiedPlaceGroup F A v).X.hom := by
  let := complexifiedPlaceAlgebra F v
  change IsAffineHom (Limits.pullback.snd A.X.hom (algebraBaseMap F (ULift.{u} ℂ)))
  infer_instance

instance complexifiedPlaceGroup_locallyOfFiniteType
    (A : GroupScheme (Spec (CommRingCat.of F))) [LocallyOfFiniteType A.X.hom] (v : Place) :
    LocallyOfFiniteType (complexifiedPlaceGroup F A v).X.hom := by
  let := complexifiedPlaceAlgebra F v
  change LocallyOfFiniteType (Limits.pullback.snd A.X.hom (algebraBaseMap F (ULift.{u} ℂ)))
  infer_instance

/-- Base change at a complexified infinite place on morphisms. -/
def complexifiedPlaceGroupMap {A B : GroupScheme (Spec (CommRingCat.of F))}
    (j : A ⟶ B) (v : Place) :
    complexifiedPlaceGroup F A v ⟶ complexifiedPlaceGroup F B v :=
  letI := complexifiedPlaceAlgebra F v
  (GroupScheme.baseChange (algebraBaseMap F (ULift.{u} ℂ))).map j

/-- The Lie kernel of the scalar-extended group at a complexified place, viewed
as a Lie algebra over `ℂ`. -/
abbrev ComplexifiedPlaceLie (A : GroupScheme (Spec (CommRingCat.of F))) (v : Place) :=
  RestrictScalars ℂ (ULift.{u} ℂ) (Additive (lieKernel (complexifiedPlaceGroup F A v) (ULift.{u} ℂ)))

/-- The differential of the base-changed morphism at a complexified place. -/
def complexifiedPlaceLieMap {A B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom A.X.hom] [IsAffineHom B.X.hom] (j : A ⟶ B) (v : Place) :
    ComplexifiedPlaceLie F A v →ₗ⁅ℂ⁆ ComplexifiedPlaceLie F B v := by
  let K := ULift.{u} ℂ
  let f := Lie.targetMapLinear (complexifiedPlaceGroupMap F j v) K
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => f.map_smul (algebraMap ℂ K c)
        (RestrictScalars.addEquiv ℂ K (Additive (lieKernel (complexifiedPlaceGroup F A v) K)) x)
      map_lie' := fun {x y} => Lie.targetMapLinear_lie
        (complexifiedPlaceGroupMap F j v) x y }

private def complexifiedPlaceTensorToLie
    (A : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] (v : Place) :
    ComplexifiedPlaceTensor F (Additive (lieKernel A F)) v ≃ₗ[ℂ] ComplexifiedPlaceLie F A v := by
  let K := ULift.{u} ℂ
  let : Algebra F K := complexifiedPlaceAlgebra F v
  let e : K ⊗[F] Additive (lieKernel A F) ≃ₗ[K]
      Additive (lieKernel (complexifiedPlaceGroup F A v) K) :=
    (Lie.kernelScalarExtension A K).trans (Lie.kernelBaseChangeLinearEquiv F K A K).symm
  exact restrictedLinearEquiv (R := ℂ) e

private theorem complexifiedPlaceTensorToLie_lie
    (A : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom] (v : Place)
    (x y : ComplexifiedPlaceTensor F (Additive (lieKernel A F)) v) :
    complexifiedPlaceTensorToLie F A v ⁅x, y⁆ =
      ⁅complexifiedPlaceTensorToLie F A v x, complexifiedPlaceTensorToLie F A v y⁆ := by
  let := complexifiedPlaceAlgebra F v
  let e := (Lie.kernelScalarExtensionLieEquiv A (ULift.{u} ℂ)).trans
    (Lie.kernelBaseChangeLieEquiv F (ULift.{u} ℂ) A).symm
  let unwrap := RestrictScalars.addEquiv ℂ (ULift.{u} ℂ) ((ULift.{u} ℂ) ⊗[F] Additive (lieKernel A F))
  exact e.map_lie (unwrap x) (unwrap y)

private theorem complexifiedPlaceTensorToLie_natural
    {A B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom A.X.hom] [IsAffineHom B.X.hom]
    [LocallyOfFiniteType A.X.hom] [LocallyOfFiniteType B.X.hom] (j : A ⟶ B) (v : Place) :
    letI := complexifiedPlaceAlgebra F v
    ∀ x : ComplexifiedPlaceTensor F (Additive (lieKernel A F)) v,
      complexifiedPlaceTensorToLie F B v
          (restrictedBaseChange (R := ℂ) (A := ULift.{u} ℂ) (Lie.targetMapLinear j F) x) =
        complexifiedPlaceLieMap F j v (complexifiedPlaceTensorToLie F A v x) := by
  let K := ULift.{u} ℂ
  let : Algebra F K := complexifiedPlaceAlgebra F v
  let eA := Lie.kernelBaseChangeLinearEquiv F K A K
  let eB := Lie.kernelBaseChangeLinearEquiv F K B K
  intro x
  let y := RestrictScalars.addEquiv ℂ K (K ⊗[F] Additive (lieKernel A F)) x
  let t := Lie.kernelScalarExtension A K y
  let s := Lie.kernelScalarExtension B K ((Lie.targetMapLinear j F).baseChange K y)
  apply eB.injective
  change eB (eB.symm s) =
    eB (Lie.targetMapLinear (complexifiedPlaceGroupMap F j v) K (eA.symm t))
  calc
    _ = s := eB.apply_symm_apply s
    _ = Lie.targetMapLinear j K t := (Lie.targetMapLinear_kernelScalarExtension j K y).symm
    _ = Lie.targetMapLinear j K (eA (eA.symm t)) :=
      congrArg (Lie.targetMapLinear j K) (eA.apply_symm_apply t).symm
    _ = _ := (Lie.kernelBaseChangeLinearEquiv_target F K K j (eA.symm t)).symm

/-- The complexified tangent module of the infinite adelic group in the
Lie-kernel coordinates of its complexified places. -/
def complexifiedTangentCoordinates :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    (ℂ ⊗[ℝ] TangentG) ≃ₗ[ℂ] (∀ v : Place, ComplexifiedPlaceLie F G v) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  exact (complexifiedTangentTensorEquiv F hsmooth).toLinearEquiv.trans <|
    (complexifiedAdeleTensorCoordinates F LieF).trans <|
    LinearEquiv.piCongrRight (complexifiedPlaceTensorToLie F G)

/-- The archimedean comparison preserves the Lie bracket at each complexified
place. -/
theorem complexifiedTangentCoordinates_lie (v : Place) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    ∀ X Y : ℂ ⊗[ℝ] TangentG, complexifiedTangentCoordinates F hsmooth ⁅X, Y⁆ v =
      ⁅complexifiedTangentCoordinates F hsmooth X v, complexifiedTangentCoordinates F hsmooth Y v⁆ := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  let e := complexifiedTangentTensorEquiv F hsmooth
  let coordinates := complexifiedAdeleTensorCoordinates F LieF
  let place := complexifiedPlaceTensorToLie F G v
  intro X Y
  change place (coordinates (e ⁅X, Y⁆) v) =
    ⁅place (coordinates (e X) v), place (coordinates (e Y) v)⁆
  rw [e.map_lie, complexifiedAdeleTensorCoordinates_lie, complexifiedPlaceTensorToLie_lie]

/-- The archimedean comparison intertwines the complexified tangent of a
group-scheme morphism with the differentials at each complexified place. -/
theorem complexifiedTangentCoordinates_natural (j : H ⟶ G) (v : Place) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F H hsmoothH
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F H hsmoothH
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    ∀ X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F e) (InfiniteAdelicGroupPoints F H),
      complexifiedTangentCoordinates F hsmooth
          (extendLieHom (pointTangentLieHom F hsmoothH hsmooth j) X) v =
        complexifiedPlaceLieMap F j v (complexifiedTangentCoordinates F hsmoothH X v) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hsmoothH
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  let := complexifiedPlaceAlgebra F v
  let eG := complexifiedTangentTensorEquiv F hsmooth
  let eH := complexifiedTangentTensorEquiv F hsmoothH
  let cG := complexifiedAdeleTensorCoordinates F LieF
  let cH := complexifiedAdeleTensorCoordinates F (Additive (lieKernel H F))
  let g := complexifiedPlaceTensorToLie F G v
  let h := complexifiedPlaceTensorToLie F H v
  intro X
  change g (cG (eG (extendLieHom (pointTangentLieHom F hsmoothH hsmooth j) X)) v) =
    complexifiedPlaceLieMap F j v (h (cH (eH X) v))
  rw [complexifiedTangentTensorEquiv_natural, complexifiedAdeleTensorCoordinates_natural]
  exact complexifiedPlaceTensorToLie_natural F j v (cH (eH X) v)

/-- The range of a complexified tangent map becomes the product of the
ranges of the corresponding complex-place differentials. -/
theorem map_range_complexifiedTangentCoordinates (j : H ⟶ G) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F H hsmoothH
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F H hsmoothH
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    (LinearMap.range (extendLieHom (pointTangentLieHom F hsmoothH hsmooth j)).toLinearMap).map
        (complexifiedTangentCoordinates F hsmooth).toLinearMap =
      Submodule.pi Set.univ fun v : Place => LinearMap.range (complexifiedPlaceLieMap F j v).toLinearMap := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hsmoothH
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F H hsmoothH
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F H) := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let a := complexifiedTangentCoordinates F hsmooth
  let b := complexifiedTangentCoordinates F hsmoothH
  let f := extendLieHom (pointTangentLieHom F hsmoothH hsmooth j)
  apply le_antisymm
  · rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩ v _
    exact ⟨b X v, (complexifiedTangentCoordinates_natural F hsmooth hsmoothH j v X).symm⟩
  · intro Y hY
    have hv (v : Place) : ∃ x : ComplexifiedPlaceLie F H v, complexifiedPlaceLieMap F j v x = Y v :=
      hY v (Set.mem_univ v)
    choose X hX using hv
    refine ⟨f (b.symm X), ⟨b.symm X, rfl⟩, ?_⟩
    change a (f (b.symm X)) = Y
    funext v
    rw [complexifiedTangentCoordinates_natural F hsmooth hsmoothH j v (b.symm X)]
    change complexifiedPlaceLieMap F j v (b (b.symm X) v) = Y v
    rw [b.apply_symm_apply]
    exact hX v

end Coordinates

end Langlands.Global.InfiniteAdelicGroupPoints
