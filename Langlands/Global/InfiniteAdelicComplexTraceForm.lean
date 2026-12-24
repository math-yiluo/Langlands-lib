import Langlands.Global.InfiniteAdelicComplexMatrix
import Langlands.Global.InfiniteAdelicTraceWeights
import Langlands.Geometry.Manifold.AdaptedCasimirAssembly
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Complexification of the real adelic matrix trace pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme
open Langlands.Geometry.Manifold.MatrixCoefficientLie
open Langlands.Geometry.Manifold.AdaptedCasimirAssembly
open scoped Langlands.GroupScheme.Lie.FieldLie

variable (F : Type) [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d n : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (ρ : MatrixRepresentation G (Fin n))

local notation "A∞" => InfiniteAdeleRing F
local notation "Place" => ArchimedeanGL.ComplexifiedPlace F
local notation "K" => (ULift ℂ : Type)
local notation "TangentG" => GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- The adelic matrix attached to a tangent direction by the dual-number point. -/
def adelicTangentMatrix (X : smoothModel F d) : Mat A∞ :=
  letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  ρ.kernelDifferential A∞ (Additive.ofMul (tangentKernel F hs X))

omit [LocallyOfFiniteType G.X.hom] in
/-- Differentiating the entries at a completion projects the adelic tangent matrix. -/
theorem matrixDifferential_placeMatrix (v : InfinitePlace F) (X : smoothModel F d) :
    letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    matrixDifferential 𝓘(ℝ, smoothModel F d) (placeMatrix F G ρ v) X =
      (adelicTangentMatrix F hs ρ X).map (Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) v) := by
  let := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  have := smoothIsManifold F G hs
  refine Matrix.ext fun i j => ?_
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun w : InfinitePlace F => w.Completion) v
  have he : (fun g => placeMatrix F G ρ v g i j) = fun g => p (realization F ρ g i j) := by
    funext g
    change (ρ.affineMatrix (CommAlgCat.of F v.Completion) (atPlace F G v g)).val i j =
      (ρ.affineMatrix (CommAlgCat.of F A∞) g).val i j v
    rw [affineMatrix_apply_eq_evaluation, affineMatrix_apply_eq_evaluation, atPlace_evaluation]
  have hd : MDifferentiableAt 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, (w : InfinitePlace F) → w.Completion)
      (fun g => realization F ρ g i j) 1 :=
    (contMDiff_realization_entry F hs ρ i j 1).mdifferentiableAt (by simp)
  rw [matrixDifferential_apply, he, mvfderiv_clm_comp _ hd p]
  exact congrArg (fun m => p (m i j)) (matrixDifferential_realization F hs ρ X)

/-- Complex-linear matrix differential in one of the factors of the complexification. -/
def complexifiedMatrixDifferential (v : Place) :
    letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    (ℂ ⊗[ℝ] TangentG) →ₗ[ℂ] Mat ℂ := by
  letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  letI := smoothChartedSpace F G hs
  letI := smoothLieGroup F G hs
  letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let C := complexifiedTangentCoordinates F hs
  let D := (complexifiedPlaceRepresentation F ρ v).kernelDifferential K
  let r : K →+* ℂ := ULift.ringEquiv.toRingHom
  refine { toFun := fun x => (D (C x v)).map r, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    rw [map_add, Pi.add_apply]
    change (D (_ + _)).map r = _
    rw [map_add, Matrix.map_add r (map_add r)]
  · intro c x
    rw [map_smul, Pi.smul_apply]
    change (D ((ULift.up c : K) • (C x v : Additive (lieKernel (complexifiedPlaceGroup F G v) K)))).map r =
      c • (D (C x v)).map r
    rw [map_smul]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rfl

/-- Evaluation of the complex-linear matrix on a real vector. -/
theorem complexifiedMatrixDifferential_one (v : Place)
    (X : letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
      letI := smoothChartedSpace F G hs
      TangentG) :
    letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    letI := realAlgebra F
    complexifiedMatrixDifferential F hs ρ v ((1 : ℂ) ⊗ₜ[ℝ] X) =
      (adelicTangentMatrix F hs ρ X).map (complexifiedAdeleEvaluation F v) :=
  kernelDifferential_complexifiedTangentCoordinates F hs ρ v X

/-- On real vectors the unweighted real trace pairing is the sum of the complex
pairings with one total unit of weight over each infinite place. -/
theorem traceForm_placeMatrix_real (X Y : smoothModel F d) :
    letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    ((traceForm (E := smoothModel F d) (N' := fun _ => Fin n)
      (𝕜' := fun w : InfinitePlace F => w.Completion) (placeMatrix F G ρ) X Y : ℝ) : ℂ) =
      ∑ v : Place, traceWeight F v * Matrix.trace
        (complexifiedMatrixDifferential F hs ρ v ((1 : ℂ) ⊗ₜ[ℝ] (X : TangentG)) *
         complexifiedMatrixDifferential F hs ρ v ((1 : ℂ) ⊗ₜ[ℝ] (Y : TangentG))) := by
  let := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := realAlgebra F
  let A := adelicTangentMatrix F hs ρ X
  let B := adelicTangentMatrix F hs ρ Y
  refine Eq.trans ?_ ((sum_re_eq_sum_traceWeight F (Matrix.trace (A * B))).trans ?_)
  · rw [traceForm_apply]
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro w _
    apply congrArg RCLike.re
    let p := Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) w
    change _ = p (Matrix.trace (A * B))
    rw [matrixDifferential_placeMatrix, matrixDifferential_placeMatrix,
      AddMonoidHom.map_trace, Matrix.map_mul]
  · apply Finset.sum_congr rfl
    intro v _
    rw [complexifiedMatrixDifferential_one, complexifiedMatrixDifferential_one,
      AddMonoidHom.map_trace, Matrix.map_mul]

/-- Complexifying the real trace form gives the weighted sum of matrix traces. -/
theorem traceForm_placeMatrix_complex :
    letI := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F G hs
    ∀ X Y : ℂ ⊗[ℝ] TangentG,
      (traceForm (E := smoothModel F d) (N' := fun _ => Fin n)
        (𝕜' := fun w : InfinitePlace F => w.Completion) (placeMatrix F G ρ)).baseChange ℂ X Y =
        ∑ v : Place, traceWeight F v * Matrix.trace
          (complexifiedMatrixDifferential F hs ρ v X * complexifiedMatrixDifferential F hs ρ v Y) := by
  let := fun w : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  intro X Y
  induction X using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Matrix.add_mul, Matrix.trace_add, mul_add,
      Finset.sum_add_distrib, hx, hy]
  | tmul c x =>
    induction Y using TensorProduct.inductionOn with
    | add y z hy hz =>
      simp only [map_add, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hy, hz]
    | tmul e y =>
      have ht (c : ℂ) (x : TangentG) :
          c ⊗ₜ[ℝ] x = c • ((1 : ℂ) ⊗ₜ[ℝ] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.BilinForm.baseChange_tmul, Complex.real_smul, traceForm_placeMatrix_real,
        Finset.sum_mul, ht c x, ht e y]
      apply Finset.sum_congr rfl
      intro v _
      rw [map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      ring

end Langlands.Global.InfiniteAdelicGroupPoints
