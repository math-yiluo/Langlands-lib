import Langlands.Global.InfiniteAdelicComplexTangentCoordinates
import Langlands.Global.InfiniteAdelicPlaceTangentKernel
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates

/-! # Matrix differentials at the complexified infinite places -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

variable (F : Type u) [Field F] [NumberField F]

local notation "A∞" => InfiniteAdeleRing F
local notation "Place" => ArchimedeanGL.ComplexifiedPlace F

/-- Evaluation above an infinite place, over the induced number-field algebra. -/
def complexifiedPlaceEvaluation (v : Place) :
    letI := complexifiedPlaceAlgebra F v
    A∞ →ₐ[F] (ULift.{u} ℂ) :=
  letI := realAlgebra F
  letI := complexifiedPlaceAlgebra F v
  { ULift.ringEquiv.symm.toRingHom.comp (complexifiedAdeleEvaluation F v).toRingHom with
    commutes' := fun _ => rfl }

theorem complexifiedAdeleTensorCoordinates_one (L : Type u) [AddCommGroup L]
    [Module F L] [FiniteDimensional F L] (v : Place) (x : A∞ ⊗[F] L) :
    letI := realAlgebra F
    letI := complexifiedPlaceAlgebra F v
    complexifiedAdeleTensorCoordinates F L ((1 : ℂ) ⊗ₜ[ℝ] (x : RestrictScalars ℝ A∞ (A∞ ⊗[F] L))) v =
      TensorProduct.map (complexifiedPlaceEvaluation F v).toLinearMap (LinearMap.id : Module.End F L) x := by
  let := realAlgebra F
  let := complexifiedPlaceAlgebra F v
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [complexifiedAdeleTensorCoordinates_tmul, one_mul, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hx, hy]

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d n : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)

local notation "LieF" => Additive (lieKernel G F)
local notation "TangentG" => GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)

set_option maxHeartbeats 4000000 in
/-- The coordinate of a real vector, compared over the original group scheme. -/
theorem complexifiedTangentCoordinates_one (v : Place)
    (X : letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
      letI := smoothChartedSpace F G hs
      TangentG) :
    letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    letI := complexifiedPlaceAlgebra F v
    Lie.kernelBaseChangeLinearEquiv F (ULift.{u} ℂ) G (ULift.{u} ℂ)
        (complexifiedTangentCoordinates F hs ((1 : ℂ) ⊗ₜ[ℝ] X) v) =
      lieKernelMapLinear G (complexifiedPlaceEvaluation F v) (Additive.ofMul (tangentKernel F hs X)) := by
  let := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  let := complexifiedPlaceAlgebra F v
  let e := Lie.kernelBaseChangeLinearEquiv F (ULift.{u} ℂ) G (ULift.{u} ℂ)
  let y : A∞ ⊗[F] LieF := tangentKernelTensorEquiv F hs X
  let z : (ULift.{u} ℂ) ⊗[F] LieF := complexifiedAdeleTensorCoordinates F LieF
    ((1 : ℂ) ⊗ₜ[ℝ] (y : RestrictScalars ℝ A∞ (A∞ ⊗[F] LieF))) v
  unfold complexifiedTangentCoordinates
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  let s := Lie.kernelScalarExtension G (ULift.{u} ℂ)
  exact (e.apply_symm_apply (s z)).trans
    ((congrArg s (complexifiedAdeleTensorCoordinates_one F LieF v y)).trans
      ((Lie.kernelScalarExtension_naturality G (complexifiedPlaceEvaluation F v) y).symm.trans
        (congrArg (lieKernelMapLinear G (complexifiedPlaceEvaluation F v))
          (kernelScalarExtension_tangentKernelTensorEquiv F hs X))))

/-- The scalar extension of a number-field representation at a complexified place. -/
def complexifiedPlaceRepresentation (ρ : MatrixRepresentation G (Fin n)) (v : Place) :
    MatrixRepresentation (complexifiedPlaceGroup F G v) (Fin n) :=
  letI := complexifiedPlaceAlgebra F v
  ρ.baseChange (algebraBaseMap F (ULift.{u} ℂ))

/-- The matrix differential on real tangent vectors is evaluated entrywise in each factor. -/
theorem kernelDifferential_complexifiedTangentCoordinates (ρ : MatrixRepresentation G (Fin n))
    (v : Place)
    (X : letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
      letI := smoothChartedSpace F G hs
      TangentG) :
    letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    letI := realAlgebra F
    ((complexifiedPlaceRepresentation F ρ v).kernelDifferential (ULift.{u} ℂ)
      (complexifiedTangentCoordinates F hs ((1 : ℂ) ⊗ₜ[ℝ] X) v)).map ULift.ringEquiv.toRingHom =
      (ρ.kernelDifferential A∞ (Additive.ofMul (tangentKernel F hs X))).map
        (complexifiedAdeleEvaluation F v) := by
  let := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let := realAlgebra F
  let := complexifiedPlaceAlgebra F v
  let x := complexifiedTangentCoordinates F hs ((1 : ℂ) ⊗ₜ[ℝ] X) v
  change ((ρ.baseChange (algebraBaseMap F (ULift.{u} ℂ))).tangentMatrix (ULift.{u} ℂ)
    (Additive.toMul (x : Additive (lieKernel (complexifiedPlaceGroup F G v) (ULift.{u} ℂ))))).map _ = _
  rw [MatrixRepresentation.tangentMatrix_baseChange]
  change (ρ.kernelDifferential (ULift.{u} ℂ) (Lie.kernelBaseChangeLinearEquiv F (ULift.{u} ℂ) G (ULift.{u} ℂ) x)).map _ = _
  unfold x
  rw [complexifiedTangentCoordinates_one, MatrixRepresentation.kernelDifferential_apply,
    lieKernelMapLinear_toMul, MatrixRepresentation.tangentMatrix_naturality]
  rfl

end Langlands.Global.InfiniteAdelicGroupPoints
